"""Reconstruct the registered scores offline from the archived collector outputs.

This starts at saved tracer responses and candidate lists. It cannot
recreate missing node internals, authenticate RPC servers or identify
the human owners of addresses. No scores from a prior run are inputs.
"""
from collections import Counter, defaultdict
import gzip
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from urllib.parse import urlsplit
from tempfile import TemporaryDirectory

if __package__:
    from .collect_network import certificate_transparency
else:
    from collect_network import certificate_transparency

HERE = Path(__file__).resolve().parent
DATA = HERE / "observations"
SPEC = "X:thiele_machine_math_spec:spec:"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def controls():
    git = json.loads((DATA / "git.json").read_text())
    require(git["run"]["id"] == 47874819657 and
            git["run"]["head_sha"] == git["hash_of_native_object"] ==
            "dbf0ae4b031f87a2770f0f1c1d9c7db24354236f" and
            git["jobs"] == [dict(id=146823574601, name="coverity",
                                 conclusion="skipped", steps=[])], "Git selection or execution")
    # Independent connections replay visibility. The pinned multi-process
    # CLI run, including the SQLite source ID, is recorded separately.
    saved = json.loads((DATA / "sqlite.json").read_text())
    require(saved["implementation"].startswith("3.45.1 ") and saved["journal"] == "wal",
            "registered SQLite version or mode")
    def check(db, name):
        observed = ["|".join(map(str, row)) for row in db.execute("select e,v,v*v from r")]
        require(saved[name] == observed, name)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "editions"
        writer, old, new = [sqlite3.connect(path, isolation_level=None) for _ in range(3)]
        try:
            require(writer.execute("pragma journal_mode=wal").fetchone() == ("wal",), "WAL")
            writer.executescript("create table r(e,v); insert into r values (0,0);")
            old.execute("begin")
            check(old, "before")
            writer.execute("update r set e=1,v=1")
            check(old, "old_after_commit")
            check(new, "new_after_commit")
            writer.executescript("begin immediate; update r set e=2,v=2;")
            check(new, "while_uncommitted")
            writer.execute("rollback")
            check(new, "after_rollback")
        finally:
            for db in (writer, old, new):
                db.close()
        reader = sqlite3.connect(path)
        try:
            check(reader, "reopened")
        finally:
            reader.close()


def inclusion(saved):
    # Reuse the collector's parser, signature checks and path algorithm.
    # Supply only the saved responses. There is no network fallback.
    base = saved["log"]["url"].rstrip("/") + "/ct/v1/"
    def read(url):
        if url == "list":
            return gzip.decompress((DATA / "ct_log_list_v100.2.json.gz").read_bytes())
        if url == "signature":
            return (DATA / "ct_log_list_v100.2.sig").read_bytes()
        require(url.startswith(base), "different log")
        endpoint = urlsplit(url).path.rsplit("/", 1)[-1]
        return json.dumps({
            "get-sth": saved["head"],
            "get-entries": {"entries": [{"leaf_input": saved["leaf_input"]}]},
            "get-proof-by-hash": saved["proof"],
        }[endpoint]).encode()

    check = certificate_transparency("list", "signature", DATA / "ct_log_list_pubkey.pem", read=read)
    require(check["list_sha256"] == saved["list"]["sha256"], "log list digest")
    monitor = saved["monitors"]["crt.sh"]
    require(monitor["published_head_for_log2026b"]["tree_size"] != check["head"]["tree_size"]
            and saved["verdicts"]["rival_independent_monitor"] == "inconclusive",
            "inspect monitor evidence again")


def child_fee(b, limit, used):
    target = limit // 2
    delta = b * abs(used - target) // (8 * target)
    return b + max(1, delta) if used > target else b - delta


def headers(data, first):
    blocks = data["blocks"]
    require([b["height"] for b in blocks] == list(range(first, first + 17)), "header range")
    require(len(data["checks"]) == 16, "pair count")
    for p, c, check in zip(blocks[:-1], blocks[1:], data["checks"], strict=True):
        require(p["hash"] == c["parent_hash"] and p["height"] == p["beacon_payload_number"]
                and p["slot"] // 32 <= data["finalized_epoch_at_collection"]
                and all(p[k] for k in ("beacon_canonical", "beacon_reports_finalized",
                                       "beacon_payload_hash_matches", "second_endpoint_hash_matches")),
                "unconfirmed parent")
        fee = child_fee(p["base_fee"], p["gas_limit"], p["gas_used"])
        require(fee == c["base_fee"] == check["observed_child_base_fee"] ==
                check["predicted_child_base_fee"] and check["established"] and
                check["rival_present"], "child fee or verdict")
    return {b["height"]: b["hash"] for b in blocks}


def lines(path):
    with gzip.open(path, "rt") as f:
        for line in f:
            yield json.loads(line)


def select(traces, samples, hashes):
    records = []
    for (height, rows), sample in zip(groupby(traces, key=lambda r: r["height"]), samples, strict=True):
        choices = [r for r in rows if r["response"]["result"]["steps"]]
        require(len(choices) == 1 and height == sample["height"]
                and hashes[height] == sample["block_hash"], "sample selection")
        selected, = choices
        tx = selected["transaction"]
        run = selected["response"]["result"]
        require(run["error"] is None and tx == sample["transaction"] and
                selected["index"] == sample["index"] and
                run["from"].lower() == sample["sender"] and run["steps"] == sample["steps"] and
                len(run["writes"]) == sample["sstore_executed"], "sample trace")
        # Multiple writes to the same slot in one transaction count once.
        final = {a.lower() + "|" + k.lower(): v.lower() for a, k, v in run["writes"]}
        require(len(final) == sample["records"], "distinct slots")
        for key, value in final.items():
            records.append(dict(id=key, value=value, height=height, index=sample["index"],
                                writer=sample["sender"], transaction=tx, candidates=[], verdict="fail"))
    return records


def follow(records, blocks, decisions, first):
    # A block lists the slots live at its start. Some records pass before
    # the next candidate in that block. A watch can bind only one value
    # per slot, so repeat occurrences are split over successive traces.
    for height, block in zip(range(first, first+7216), blocks, strict=True):
        require(block["height"] == height and "error" not in block, "coverage gap")
        if not block["candidates"]:
            continue
        active = [r for r in records if r["verdict"] != "pass" and
                  r["height"] <= height <= r["height"] + 7200]
        previous = -1
        for index, tx, slots in block["candidates"]:
            require(previous < index < block["transactions"], "transaction order")
            previous = index
            hits = [r for r in active if r["id"] in slots and
                    (r["height"], r["index"]) < (height, index)]
            require(Counter(r["id"] for r in hits) == Counter(slots), "candidate list")
            groups = defaultdict(list)
            for r in hits:
                if r["verdict"] != "pass":
                    groups[r["id"]].append(r)
            for j in range(max(map(len, groups.values()), default=0)):
                watched = [rs[j] for rs in groups.values() if len(rs) > j]
                row = next(decisions, None)
                require(row and (row["height"], row["index"], row["transaction"]) ==
                        (height, index, tx) and row["watch"] == {r["id"]: r["value"] for r in watched},
                        "missing or mismatched decision")
                trace = row["response"]["result"]
                digest = sha256(json.dumps(row["response"]).encode()).hexdigest()
                sender = trace["from"].lower()
                for r in watched:
                    branches = r["id"] in trace["branches"]
                    ok = trace["error"] is None
                    r["candidates"].append(dict(height=height, index=index, transaction=tx,
                                                sender=sender, success=ok, branched=branches,
                                                trace_sha256=digest))
                    if ok and branches and sender != r["writer"]:
                        r["verdict"] = "pass"
    require(next(decisions, None) is None, "unused decisions")


def audit(first, suffix, expected, failures):
    def path(name, ext):
        return DATA / f"ethereum_{name}{suffix}.{ext}"
    hashes = headers(json.loads(path("blocks", "json").read_text()), first)
    with gzip.open(path("reliance", "json.gz")) as stream:
        archive = json.load(stream)
    require(not archive["gaps"] and archive["window"] == 7200, "incomplete sample")
    require([r["height"] for r in archive["samples"]] == list(range(first, first+16)), "sample range")
    def traces(name):
        return lines(path("reliance_" + name, "jsonl.gz"))
    rows = select(traces("samples"), archive["samples"], hashes)
    follow(rows, traces("blocks"), traces("decisions"), first)
    for r, old in zip(rows, archive["records"], strict=True):
        require(all(old[k] == v for k, v in r.items()) and not old.get("gaps"), "changed record")
    by_tx = defaultdict(list)
    why = Counter()
    for r in rows:
        passed = r["verdict"] == "pass"
        by_tx[r["transaction"]].append(passed)
        if not passed:
            cs = r["candidates"]
            why["untouched" if not cs else "own" if any(c["branched"] and c["success"] for c in cs)
                else "failed" if any(c["branched"] for c in cs) else "unused"] += 1
    k = sum(sum(vals) for vals in by_tx.values())
    n = len(rows)
    p, t = sum(map(any, by_tx.values())), len(by_tx)
    require((k, n, p, t) == expected and why == failures, ((k, n, p, t), why))
    result = dict(N=n, k=k, f=n-k, u=0, a="pass" if k == n else "fail",
                  b="pass" if 2*k > n else "fail", c="pass" if k else "fail")
    summary = json.loads(path("reliance_summary", "json").read_text())
    require(summary["score"] == archive["score"] == result and not summary["gaps"], "write verdict")
    if suffix:
        vote = summary["transactions"]
        require((vote["T"], vote["p"], vote["q"], vote["r"], vote["claim"]) ==
                (t, p, t-p, 0, "pass" if 2*p > t else "fail"), "fresh verdict")
    return result


def replay():
    controls()
    inclusion(json.loads((DATA / "ct.json").read_text()))
    example = subprocess.run([sys.executable, "monograph/checks/ch19_worth_keeping.py"],
                             cwd=HERE.parents[1], text=True, check=True, stdout=subprocess.PIPE)
    require(example.stdout.splitlines()[-1] == "failures: 0 []", "chapter 19 examples")
    require([child_fee(800, 200, g) for g in (200, 100, 0)] == [900, 800, 700] and
            [child_fee(80, 200, g) for g in (99, 101)] == [80, 81], "rounding")
    audit(22000000, "", (99, 211, 11, 16), dict(untouched=70, own=24, unused=18))
    audit(23000000, "_amendment3", (72, 119, 13, 14), dict(untouched=6, own=10, unused=31))
    return ("RELIANCE", "L-69b", "L-71", "L-71c", SPEC+"pointer-thesis", SPEC+"pointer-revised")


if __name__ == "__main__":
    print(*replay(), sep="\n")
