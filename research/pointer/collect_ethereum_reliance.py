"""Decide the Ethereum priced-record verdicts under amendment 2 (Python standard library).

Sample: blocks 22,000,000-22,000,015; in each, the first successful transaction
that runs an instruction; its records are the storage slots set by SSTORE in
frames that did not revert, with their values at the end of the transaction.

A record is relied on when a later successful transaction from another sender,
later in the same block or within the next 7,200 blocks, reads the slot while it
holds the recorded value and the loaded value reaches a JUMPI condition through
the stack of a frame that did not revert. Candidates come from per-block
storage-access traces; each candidate is decided by a stack-taint tracer.

    python research/pointer/collect_ethereum_reliance.py --out research/pointer/observations

Amendment 3's fresh sample uses the same collector with the heights changed:

    python research/pointer/collect_ethereum_reliance.py --first 23000000 --suffix _amendment3 \
        --out research/pointer/observations
"""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import gzip
import zlib
import hashlib
import json
from pathlib import Path
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

FIRST, LAST_PARENT, WINDOW = 22_000_000, 22_000_015, 7_200
ARITH = list(range(0x01, 0x0C)) + list(range(0x10, 0x1E))  # ADD..SIGNEXTEND, LT..SAR

# (pops, pushes) for every opcode the taint tracer does not handle by name.
TABLE = {0x00: (0, 0), 0x20: (2, 1), 0x30: (0, 1), 0x31: (1, 1), 0x32: (0, 1), 0x33: (0, 1),
         0x34: (0, 1), 0x35: (1, 1), 0x36: (0, 1), 0x37: (3, 0), 0x38: (0, 1), 0x39: (3, 0),
         0x3A: (0, 1), 0x3B: (1, 1), 0x3C: (4, 0), 0x3D: (0, 1), 0x3E: (3, 0), 0x3F: (1, 1),
         0x40: (1, 1), 0x41: (0, 1), 0x42: (0, 1), 0x43: (0, 1), 0x44: (0, 1), 0x45: (0, 1),
         0x46: (0, 1), 0x47: (0, 1), 0x48: (0, 1), 0x49: (1, 1), 0x4A: (0, 1), 0x50: (1, 0),
         0x51: (1, 1), 0x52: (2, 0), 0x53: (2, 0), 0x55: (2, 0), 0x56: (1, 0), 0x58: (0, 1),
         0x59: (0, 1), 0x5A: (0, 1), 0x5B: (0, 0), 0x5C: (1, 1), 0x5D: (2, 0), 0x5E: (3, 0),
         0xA0: (2, 0), 0xA1: (3, 0), 0xA2: (4, 0), 0xA3: (5, 0), 0xA4: (6, 0), 0xF0: (3, 1),
         0xF1: (7, 1), 0xF2: (7, 1), 0xF3: (2, 0), 0xF4: (6, 1), 0xF5: (4, 1), 0xFA: (6, 1),
         0xFD: (2, 0), 0xFE: (0, 0), 0xFF: (1, 0)}
for op in ARITH:
    TABLE[op] = (3, 1) if op in (0x08, 0x09) else (1, 1) if op in (0x15, 0x19) else (2, 1)

FRAMES = """
 frames: [],
 cur: function() { if (this.frames.length == 0) this.frames.push({sh: [], ev: []}); return this.frames[this.frames.length - 1]; },
 enter: function(frame) { this.frames.push({sh: [], ev: []}); },
 exit: function(res) { var f = this.frames.pop(); if (!res.getError()) { var p = this.cur(); for (var i = 0; i < f.ev.length; i++) p.ev.push(f.ev[i]); } },
 fault: function(log, db) {},
 word: function(v) { return toHex(toWord("0x" + v.toString(16))); },
"""

SAMPLE_TRACER = "{ steps: 0," + FRAMES + """
 step: function(log, db) {
   var f = this.cur(); this.steps++;
   if (log.op.toNumber() == 0x55) f.ev.push([toHex(log.contract.getAddress()), this.word(log.stack.peek(0)), this.word(log.stack.peek(1))]);
 },
 result: function(ctx, db) { return {from: toHex(ctx.from), error: ctx.error || null, steps: this.steps, writes: ctx.error ? [] : this.cur().ev}; }
}"""

TAINT_TRACER = ("{ watch: WATCH, tab: TABLE, arith: ARITH," + FRAMES + """
 step: function(log, db) {
   var f = this.cur(), sh = f.sh, n = log.stack.length(), op = log.op.toNumber(), i, t, v;
   if (sh.length != n) { sh.length = 0; for (i = 0; i < n; i++) sh.push(null); }
   if (op == 0x5f || (op >= 0x60 && op <= 0x7f)) { sh.push(null); return; }
   if (op >= 0x80 && op <= 0x8f) { sh.push(sh[n - (op - 0x7f)]); return; }
   if (op >= 0x90 && op <= 0x9f) { i = n - 1 - (op - 0x8f); t = sh[n - 1]; sh[n - 1] = sh[i]; sh[i] = t; return; }
   if (op == 0x54) {
     var key = this.word(log.stack.peek(0)), id = toHex(log.contract.getAddress()) + "|" + key, tag = null;
     if (this.watch[id] !== undefined && toHex(db.getState(log.contract.getAddress(), toWord(key))) == this.watch[id]) tag = id;
     sh.pop(); sh.push(tag); return;
   }
   if (op == 0x57) { if (sh[n - 2] !== null) f.ev.push(sh[n - 2]); sh.pop(); sh.pop(); return; }
   var e = this.tab[op];
   if (e === undefined) { sh.length = 0; return; }
   t = null;
   for (i = 0; i < e[0]; i++) { v = sh.pop(); if (t === null && v !== null && v !== undefined) t = v; }
   if (e[1] == 1) sh.push(this.arith.indexOf(op) >= 0 ? t : null);
 },
 result: function(ctx, db) { return {from: toHex(ctx.from), error: ctx.error || null, branches: ctx.error ? [] : this.cur().ev}; }
}""").replace("TABLE", json.dumps({str(k): list(v) for k, v in TABLE.items()})).replace("ARITH", json.dumps(ARITH))


class Endpoint:
    def __init__(self, url, attempts=6):
        self.url, self.attempts = url, attempts

    def call(self, method, params, timeout=120, attempts=None):
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
        last = None
        attempts = attempts or self.attempts
        for attempt in range(attempts):
            try:
                req = Request(self.url, data=body, headers={"Content-Type": "application/json",
                                                           "User-Agent": "pointer-audit/2"})
                with urlopen(req, timeout=timeout) as r:
                    raw = r.read()
                reply = json.loads(raw)
                if "result" in reply and reply["result"] is not None:
                    return reply["result"], raw
                last = reply.get("error")
            except (HTTPError, URLError, TimeoutError, ValueError, OSError) as exc:
                last = repr(exc)
            time.sleep(min(60, 2 ** attempt))
        raise RuntimeError(f"{method} failed after {attempts} attempts: {last}")


def sample(headers, tracer, kept, first=FIRST, last_parent=LAST_PARENT):
    records, picks = [], []
    for n in range(first, last_parent + 1):
        block, _ = headers.call("eth_getBlockByNumber", [hex(n), True])
        pick = dict(height=n, block_hash=block["hash"], status="no successful contract transaction")
        # The registered endpoint has pruned receipts this old; take them from the trace endpoint,
        # bound to the registered endpoint's block hash.
        receipts = {r["transactionHash"]: r for r in tracer.call("eth_getBlockReceipts", [hex(n)])[0]}
        for index, tx in enumerate(block["transactions"]):
            receipt = receipts[tx["hash"]]
            if receipt["blockHash"] != block["hash"]:
                raise SystemExit(f"block {n}: endpoints disagree on the block hash")
            if int(receipt["status"], 16) != 1:
                continue
            run, raw = tracer.call("debug_traceTransaction", [tx["hash"], {"tracer": SAMPLE_TRACER, "timeout": "60s"}])
            if run["error"] is not None:
                raise SystemExit(f"{tx['hash']}: receipt reports success but the trace reports {run['error']}")
            kept.write(json.dumps(dict(height=n, index=index, transaction=tx["hash"], response=json.loads(raw))) + "\n")
            if run["steps"] == 0:
                continue
            final = {}
            for addr, key, value in run["writes"]:
                final[(addr.lower(), key.lower())] = value.lower()
            pick.update(status="sampled", index=index, transaction=tx["hash"], sender=tx["from"].lower(),
                        steps=run["steps"], sstore_executed=len(run["writes"]), records=len(final),
                        trace_sha256=hashlib.sha256(raw).hexdigest())
            for (addr, key), value in final.items():
                records.append(dict(id=f"{addr}|{key}", contract=addr, slot=key, value=value, height=n,
                                    index=index, transaction=tx["hash"], writer=tx["from"].lower()))
            break
        picks.append(pick)
    return picks, records


def decide(group, tx, b, index, tracer, open_, kept, logged=None):
    """Trace one candidate transaction for records whose slots it touched.

    A resumed scan passes the responses an interrupted run already logged; those are reused as kept."""
    watch = {r["id"]: r["value"] for r in group}
    reply = (logged or {}).get((tx, json.dumps(watch, sort_keys=True)))
    if reply is None:
        _, raw = tracer.call("debug_traceTransaction",
                             [tx, {"tracer": TAINT_TRACER.replace("WATCH", json.dumps(watch)), "timeout": "60s"}])
        reply = json.loads(raw)
    raw = json.dumps(reply).encode()
    run = reply["result"]
    kept.write(json.dumps(dict(height=b, index=index, transaction=tx, watch=watch, response=reply)) + "\n")
    for r in group:
        branched = r["id"] in run["branches"]
        r["candidates"].append(dict(height=b, index=index, transaction=tx, sender=run["from"].lower(),
                                    success=run["error"] is None, branched=branched,
                                    trace_sha256=hashlib.sha256(raw).hexdigest()))
        if run["error"] is None and branched and run["from"].lower() != r["writer"]:
            r["verdict"] = "pass"
            open_.pop(r["id"] + "@" + r["transaction"], None)


def read_log(path):
    """Read a gzip JSON-lines log, keeping every complete line of a log cut off mid-write."""
    out = []
    try:
        with gzip.open(path, "rt") as f:
            for line in f:
                try:
                    out.append(json.loads(line))
                except ValueError:
                    break
    except (EOFError, OSError, zlib.error):
        pass
    return out


def scan(records, tracer, blocks_log, decisions_log, workers, resume=False, first=FIRST):
    open_ = {r["id"] + "@" + r["transaction"]: r for r in records}
    for r in records:
        r.update(verdict=None, candidates=[])
    end = max(r["height"] for r in records) + WINDOW
    gaps, replay, logged = [], {}, {}
    if resume:
        # An interrupted run's complete block lines are replayed from its candidate lists, and its
        # decision responses reused; only what it did not log is fetched again.
        for line in read_log(blocks_log):
            if "error" not in line:
                replay[line["height"]] = line
        for d in read_log(decisions_log):
            logged[(d["transaction"], json.dumps(d["watch"], sort_keys=True))] = d["response"]
        print(f"resuming: {len(replay)} block lines and {len(logged)} decisions logged", flush=True)
    first_live = max(replay) + 1 if replay else first

    def fetch(b):
        try:
            res, raw = tracer.call("debug_traceBlockByNumber",
                                   [hex(b), {"tracer": "prestateTracer", "tracerConfig": {"disableCode": True}}],
                                   timeout=180, attempts=10)
            bad = [e.get("txHash") for e in res if "error" in e or e.get("result") is None]
            if bad:
                return b, None, None, f"transactions not traced: {bad}"
            return b, res, hashlib.sha256(raw).hexdigest(), None
        except RuntimeError as exc:
            return b, None, None, str(exc)

    def blocks(pool):
        for b in range(first, first_live):
            yield (b, None, None, None) if b in replay else fetch(b)
        ahead = deque()
        for b in range(first_live, end + 1):
            ahead.append(pool.submit(fetch, b))
            if len(ahead) >= 4 * workers:
                yield ahead.popleft().result()
        while ahead:
            yield ahead.popleft().result()

    with ThreadPoolExecutor(workers) as pool:
        stream = blocks(pool)
        old_blocks, old_decisions = (blocks_log.with_suffix(".partial"), decisions_log.with_suffix(".partial"))
        if resume:
            blocks_log.rename(old_blocks)
            decisions_log.rename(old_decisions)
        with gzip.open(blocks_log, "wt") as log, gzip.open(decisions_log, "wt") as kept:
            for b, res, digest, err in stream:
                if not open_:
                    break
                live = [r for r in open_.values() if r["height"] <= b <= r["height"] + WINDOW]
                touched = []
                if b in replay:
                    line = replay[b]
                    for index, tx, ids in line["candidates"]:
                        hits = [r for r in live if r["id"] in ids and (b > r["height"] or index > r["index"])]
                        if hits:
                            touched.append((index, tx, hits))
                    log.write(json.dumps(line) + "\n")
                elif err is not None:
                    gaps.append(dict(height=b, error=err))
                    log.write(json.dumps(dict(height=b, error=err)) + "\n")
                else:
                    for index, entry in enumerate(res):
                        state = entry.get("result") or {}
                        slots = {(a.lower(), k.lower()) for a, acct in state.items()
                                 for k in (acct.get("storage") or {})}
                        hits = [r for r in live if (r["contract"], r["slot"]) in slots
                                and (b > r["height"] or index > r["index"])]
                        if hits:
                            touched.append((index, entry["txHash"], hits))
                    log.write(json.dumps(dict(height=b, transactions=len(res), sha256=digest,
                                              candidates=[[i, h, [r["id"] for r in rs]] for i, h, rs in touched]))
                              + "\n")
                for index, tx, hits in touched:
                    groups = []
                    for r in hits:
                        if r["verdict"] is not None:
                            continue
                        group = next((g for g in groups if r["id"] not in {x["id"] for x in g}), None)
                        if group is None:
                            groups.append([r])
                        else:
                            group.append(r)
                    for group in groups:
                        try:
                            decide(group, tx, b, index, tracer, open_, kept, logged)
                        except RuntimeError as exc:
                            gaps.append(dict(height=b, transaction=tx, error=str(exc)))
                for key in [k for k, r in open_.items() if b >= r["height"] + WINDOW]:
                    r = open_.pop(key)
                    r["gaps"] = [g["height"] for g in gaps if r["height"] <= g["height"] <= r["height"] + WINDOW]
                    r["verdict"] = "inconclusive" if r["gaps"] else "fail"
                if b >= first_live:
                    log.flush()
                    kept.flush()
                if b % 200 == 0:
                    print(f"block {b}: {len(open_)} records open, {len(gaps)} gaps", flush=True)
        if resume:
            old_blocks.unlink()
            old_decisions.unlink()
    for r in records:
        if r["verdict"] is None:
            r["gaps"] = [g["height"] for g in gaps if r["height"] <= g["height"] <= r["height"] + WINDOW]
            r["verdict"] = "inconclusive"
    return gaps


def retry_gaps(out, tracer, suffix=""):
    """Retry blocks or candidates that failed during the scan, then rescore (amendment 2's repeated attempts)."""
    path = out / f"ethereum_reliance{suffix}.json.gz"
    data = json.loads(gzip.decompress(path.read_bytes()))
    records, still = data["records"], []
    with gzip.open(out / f"ethereum_reliance_retries{suffix}.jsonl.gz", "wt") as kept:
        for gap in data["gaps"]:
            b = gap["height"]
            open_ = {r["id"] + "@" + r["transaction"]: r for r in records
                     if r["verdict"] != "pass" and r["height"] <= b <= r["height"] + WINDOW}
            if not open_:
                continue
            try:
                res, raw = tracer.call("debug_traceBlockByNumber",
                                       [hex(b), {"tracer": "prestateTracer", "tracerConfig": {"disableCode": True}}],
                                       timeout=180, attempts=10)
                if any("error" in e or e.get("result") is None for e in res):
                    raise RuntimeError("transactions not traced")
                kept.write(json.dumps(dict(height=b, transactions=len(res),
                                           sha256=hashlib.sha256(raw).hexdigest())) + "\n")
                for index, entry in enumerate(res):
                    if "transaction" in gap and entry["txHash"] != gap["transaction"]:
                        continue
                    slots = {(a.lower(), k.lower()) for a, acct in entry["result"].items()
                             for k in (acct.get("storage") or {})}
                    hits = [r for r in open_.values() if r["verdict"] != "pass" and (r["contract"], r["slot"]) in slots
                            and (b > r["height"] or index > r["index"])]
                    groups = []
                    for r in hits:
                        group = next((g for g in groups if r["id"] not in {x["id"] for x in g}), None)
                        (groups.append([r]) if group is None else group.append(r))
                    for group in groups:
                        decide(group, entry["txHash"], b, index, tracer, open_, kept)
                gap["retried"] = "traced"
            except RuntimeError as exc:
                gap["retried"] = f"failed again: {exc}"
                still.append(b)
    for r in records:
        if r["verdict"] != "pass":
            r["gaps"] = [b for b in still if r["height"] <= b <= r["height"] + WINDOW]
            r["verdict"] = "inconclusive" if r["gaps"] else "fail"
    data["score"] = score(records)
    path.write_bytes(gzip.compress((json.dumps(data, indent=1) + "\n").encode(), mtime=0))
    summarize(out, data, suffix)


def summarize(out, data, suffix=""):
    """Write the small summary: the score, why each failed record failed, and counts per sampled transaction."""
    why = {}
    for r in data["records"]:
        if r["verdict"] == "pass":
            continue
        c = r["candidates"]
        reason = ("never touched by a later transaction" if not c
                  else "acted on only by the transaction's own sender" if any(
                      x["branched"] and x["success"] and x["sender"] == r["writer"] for x in c)
                  else "acted on only in transactions that failed" if any(x["branched"] for x in c)
                  else "read or written later, never branched on")
        why[reason] = why.get(reason, 0) + 1
    per = {}
    for r in data["records"]:
        row = per.setdefault(r["transaction"], dict(height=r["height"], records=0, passed=0))
        row["records"] += 1
        row["passed"] += r["verdict"] == "pass"
    summary = dict(rule="amendment-2.md", score=data["score"], gaps=data["gaps"], failed_records=why,
                   per_transaction=sorted(per.values(), key=lambda x: x["height"]))
    if suffix:
        # A fresh sample (amendment 3) is also scored per transaction.
        summary.update(heights=data.get("heights"), transactions=score_transactions(data["records"]))
    (out / f"ethereum_reliance_summary{suffix}.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary["score"]))
    if suffix:
        print(json.dumps({k: v for k, v in summary["transactions"].items() if k != "per_transaction"}))


def score(records):
    n = len(records)
    k = sum(r["verdict"] == "pass" for r in records)
    f = sum(r["verdict"] == "fail" for r in records)
    u = n - k - f
    return dict(N=n, k=k, f=f, u=u,
                a="pass" if k == n else "fail" if f else "inconclusive",
                b="pass" if 2 * k > n else "fail" if 2 * (k + u) <= n else "inconclusive",
                c="pass" if k >= 1 else "fail" if f == n else "inconclusive")


def score_transactions(records):
    """Amendment 3: among transactions that made a priced record, one passes when any of its records passes,
    fails when all fail, and is inconclusive otherwise; the claim passes if 2p > T, fails if 2(p + r) <= T."""
    per = {}
    for r in records:
        per.setdefault((r["height"], r["transaction"]), []).append(r)
    rows = []
    for (height, tx), rs in sorted(per.items()):
        verdicts = [r["verdict"] for r in rs]
        verdict = ("pass" if "pass" in verdicts else "fail" if all(v == "fail" for v in verdicts)
                   else "inconclusive")
        rows.append(dict(height=height, transaction=tx, records=len(rs), passed=verdicts.count("pass"),
                         failed=verdicts.count("fail"), verdict=verdict,
                         gaps=sorted({g for r in rs for g in r.get("gaps") or []})))
    t = len(rows)
    p = sum(x["verdict"] == "pass" for x in rows)
    q = sum(x["verdict"] == "fail" for x in rows)
    r = t - p - q
    claim = "pass" if 2 * p > t else "fail" if 2 * (p + r) <= t else "inconclusive"
    return dict(rule="amendment-3.md", T=t, p=p, q=q, r=r, claim=claim,
                untraced_blocks=sorted({g for x in rows for g in x["gaps"]}), per_transaction=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--headers", default="https://ethereum-rpc.publicnode.com")
    ap.add_argument("--traces", default="https://eth.drpc.org")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--first", type=int, default=FIRST,
                    help="first of the sixteen sampled parents (registered: 22000000; amendment 3: 23000000)")
    ap.add_argument("--suffix", default="", help="appended to every output file name, e.g. _amendment3")
    ap.add_argument("--sample-only", action="store_true", help="stop after choosing the sample")
    ap.add_argument("--resume", action="store_true", help="continue an interrupted scan from its logs")
    ap.add_argument("--retry-gaps", action="store_true", help="retry the blocks a finished scan could not trace")
    args = ap.parse_args()
    headers, tracer = Endpoint(args.headers), Endpoint(args.traces)
    first, last_parent, sfx = args.first, args.first + (LAST_PARENT - FIRST), args.suffix
    if args.retry_gaps:
        retry_gaps(args.out, tracer, sfx)
        return
    if int(headers.call("eth_chainId", [])[0], 16) != 1 or int(tracer.call("eth_chainId", [])[0], 16) != 1:
        raise SystemExit("both endpoints must serve Ethereum mainnet")
    finalized = int(headers.call("eth_getBlockByNumber", ["finalized", False])[0]["number"], 16)
    args.out.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.out / f"ethereum_reliance_samples{sfx}.jsonl.gz", "wt") as kept:
        picks, records = sample(headers, tracer, kept, first, last_parent)
    print(f"sampled {len(records)} records from {sum(p['status'] == 'sampled' for p in picks)} transactions", flush=True)
    if args.sample_only:
        print(json.dumps(picks, indent=1))
        return
    gaps = scan(records, tracer, args.out / f"ethereum_reliance_blocks{sfx}.jsonl.gz",
                args.out / f"ethereum_reliance_decisions{sfx}.jsonl.gz", args.workers, args.resume, first)
    result = score(records)
    data = dict(rule="amendment-2.md", headers=args.headers, traces=args.traces,
                finalized_at_collection=finalized, window=WINDOW, samples=picks, records=records, gaps=gaps,
                score=result)
    if sfx:
        data["heights"] = [first, last_parent]
    (args.out / f"ethereum_reliance{sfx}.json.gz").write_bytes(
        gzip.compress((json.dumps(data, indent=1) + "\n").encode(), mtime=0))
    summarize(args.out, data, sfx)


if __name__ == "__main__":
    main()
