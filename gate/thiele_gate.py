#!/usr/bin/env python3
"""thiele-gate: a merge gate whose "verified" mark only a real check can raise.

A mark is established when it goes up only right after a passing check of the
very claim it records, with nothing that claim is about changed in between.
Here the claim is "check C passes on tree T", and the gate enforces it with
four bindings that a change's author cannot supply:

  1. the tree: a receipt names the git tree ID of the exact content merged;
  2. the check: the receipt names the digest of the check's definition (the
     files that make up the check: tests, harness, workflow), computed from
     that same tree;
  3. the approval: that digest must be approved before the change, by the
     policy on the base branch or by an approver who is not the author;
  4. the runner: the receipt is signed by a runner key listed in the base
     branch's policy, which the author does not hold.

Policy is always read from the base branch, never from the change.  The check
runs on an export of the tree, never on a working directory.  A receipt is an
in-toto Statement (test-result predicate) in a DSSE envelope, signed Ed25519.

Commands:
  keygen   make an Ed25519 key pair
  digest   print a tree's ID and each check's definition digest
  run      run a check on a tree's export and write a signed receipt
  approve  sign an approval of a check-definition digest
  verify   decide whether a candidate may merge
  history  report rewritten history and author changes between two heads
"""

from __future__ import annotations

import argparse
import base64
import fnmatch
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

STATEMENT_TYPE = "https://in-toto.io/Statement/v1"
TEST_RESULT = "https://in-toto.io/attestation/test-result/v0.1"
APPROVAL = "https://thiele-machine.org/gate/definition-approval/v0.1"
PAYLOAD_TYPE = "application/vnd.in-toto+json"
POLICY_PATH = ".thiele-gate/policy.json"


# --------------------------------------------------------------------------
# git

def git(repo: Path, *args: str, input: bytes | None = None) -> str:
    out = subprocess.run(["git", "-C", str(repo), *args], input=input,
                         capture_output=True, check=True)
    return out.stdout.decode()


def tree_of(repo: Path, rev: str) -> str:
    return git(repo, "rev-parse", f"{rev}^{{tree}}").strip()


def tree_entries(repo: Path, rev: str) -> list[tuple[str, str]]:
    """(path, blob id) for every file in the tree, sorted by path."""
    rows = []
    for line in git(repo, "ls-tree", "-r", "--full-tree", "-z", rev).split("\0"):
        if not line:
            continue
        meta, path = line.split("\t", 1)
        _mode, kind, oid = meta.split()
        if kind == "blob":
            rows.append((path, oid))
    return sorted(rows)


def read_at(repo: Path, rev: str, path: str) -> str | None:
    try:
        return git(repo, "show", f"{rev}:{path}")
    except subprocess.CalledProcessError:
        return None


# --------------------------------------------------------------------------
# keys and signatures (DSSE, Ed25519)

def keyid(pub: Ed25519PublicKey) -> str:
    raw = pub.public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    return "ed25519:" + hashlib.sha256(raw).hexdigest()[:32]


def load_private(path: Path) -> Ed25519PrivateKey:
    return serialization.load_pem_private_key(path.read_bytes(), password=None)


def public_from_b64(text: str) -> Ed25519PublicKey:
    return Ed25519PublicKey.from_public_bytes(base64.b64decode(text))


def public_b64(pub: Ed25519PublicKey) -> str:
    raw = pub.public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    return base64.b64encode(raw).decode()


def pae(payload_type: str, payload: bytes) -> bytes:
    t = payload_type.encode()
    return b"DSSEv1 %d %s %d %s" % (len(t), t, len(payload), payload)


def sign_envelope(statement: dict, key: Ed25519PrivateKey) -> dict:
    payload = json.dumps(statement, sort_keys=True, separators=(",", ":")).encode()
    sig = key.sign(pae(PAYLOAD_TYPE, payload))
    return {"payloadType": PAYLOAD_TYPE,
            "payload": base64.b64encode(payload).decode(),
            "signatures": [{"keyid": keyid(key.public_key()),
                            "sig": base64.b64encode(sig).decode()}]}


def open_envelope(env: dict, trusted: dict[str, Ed25519PublicKey]) -> tuple[dict | None, str, str]:
    """(statement, signer keyid, problem).  statement is None unless a trusted key signed it."""
    try:
        payload = base64.b64decode(env["payload"])
        sigs = env["signatures"]
        if env.get("payloadType") != PAYLOAD_TYPE:
            return None, "", "wrong payload type"
    except (KeyError, TypeError, ValueError):
        return None, "", "malformed envelope"
    for s in sigs:
        kid = s.get("keyid", "")
        pub = trusted.get(kid)
        if pub is None:
            continue
        try:
            pub.verify(base64.b64decode(s["sig"]), pae(PAYLOAD_TYPE, payload))
        except (InvalidSignature, ValueError, KeyError):
            return None, kid, "signature does not verify"
        return json.loads(payload), kid, ""
    names = ", ".join(s.get("keyid", "?") for s in sigs) or "none"
    return None, "", f"no signature from a trusted key (signed by {names})"


# --------------------------------------------------------------------------
# policy

@dataclass
class Check:
    name: str
    command: list[str]
    definition: list[str]
    approved: set[str] = field(default_factory=set)
    report: str | None = None       # JUnit XML the command must write, relative to the export
    min_tests: int = 0              # the report must show at least this many tests, all passed


@dataclass
class Policy:
    checks: list[Check]
    runners: dict[str, Ed25519PublicKey]
    approvers: dict[str, tuple[Ed25519PublicKey, str]]   # keyid -> (key, identity)
    identities: dict[str, str]                            # email -> identity


def load_policy(repo: Path, base: str) -> Policy:
    text = read_at(repo, base, POLICY_PATH)
    if text is None:
        raise SystemExit(f"no policy at {base}:{POLICY_PATH}")
    data = json.loads(text)
    runners = {}
    for r in data.get("runners", []):
        pub = public_from_b64(r["public_key"])
        runners[keyid(pub)] = pub
    approvers = {}
    for a in data.get("approvers", []):
        pub = public_from_b64(a["public_key"])
        approvers[keyid(pub)] = (pub, a["identity"])
    checks = [Check(c["name"], c["command"], c["definition"], set(c.get("approved", [])),
                    c.get("report"), int(c.get("min_tests", 0)))
              for c in data["checks"]]
    return Policy(checks, runners, approvers, data.get("identities", {}))


def definition_digest(repo: Path, rev: str, patterns: list[str]) -> str:
    h = hashlib.sha256()
    for path, oid in tree_entries(repo, rev):
        if any(fnmatch.fnmatchcase(path, p) for p in patterns):
            h.update(f"{path}\0{oid}\n".encode())
    return h.hexdigest()


# --------------------------------------------------------------------------
# run a check on an export of the tree

def export_tree(repo: Path, rev: str, dest: Path) -> None:
    data = subprocess.run(["git", "-C", str(repo), "archive", "--format=tar", rev],
                          capture_output=True, check=True).stdout
    with tempfile.TemporaryFile() as f:
        f.write(data)
        f.seek(0)
        with tarfile.open(fileobj=f) as tar:
            tar.extractall(dest, filter="data")


def read_report(path: Path, min_tests: int) -> tuple[bool, str]:
    """Positive evidence: a JUnit report with enough tests, none failed or skipped.

    An exit status of 0 is not enough.  Code under test runs inside the test
    process and can end it early with status 0 (os._exit(0) at import); then no
    report is written and the check fails here."""
    import xml.etree.ElementTree as ET
    if not path.is_file():
        return False, "the check wrote no test report"
    try:
        root = ET.parse(path).getroot()
    except ET.ParseError:
        return False, "the test report does not parse"
    suites = [root] if root.tag == "testsuite" else root.findall("testsuite")
    total = sum(int(s.get("tests", 0)) for s in suites)
    bad = sum(int(s.get(k, 0)) for s in suites for k in ("failures", "errors", "skipped"))
    if total < min_tests:
        return False, f"the report shows {total} tests, fewer than the {min_tests} required"
    if bad:
        return False, f"the report shows {bad} failed, errored or skipped tests"
    return True, f"{total} tests passed"


def run_check(repo: Path, rev: str, base: str, name: str, key: Ed25519PrivateKey,
              timeout: int = 3600) -> dict:
    policy = load_policy(repo, base)
    check = next((c for c in policy.checks if c.name == name), None)
    if check is None:
        raise SystemExit(f"check {name!r} is not in the base policy")
    tree = tree_of(repo, rev)
    digest = definition_digest(repo, rev, check.definition)
    with tempfile.TemporaryDirectory() as tmp:
        export_tree(repo, rev, Path(tmp))
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        try:
            proc = subprocess.run(check.command, cwd=tmp, env=env, capture_output=True,
                                  timeout=timeout)
            passed = proc.returncode == 0
            tail = (proc.stdout + proc.stderr).decode(errors="replace")[-2000:]
        except subprocess.TimeoutExpired:
            passed, tail = False, "timed out"
        if passed and check.report:
            passed, why = read_report(Path(tmp) / check.report, check.min_tests)
            tail += "\n[thiele-gate] " + why
    statement = {
        "_type": STATEMENT_TYPE,
        "subject": [{"name": "git-tree", "digest": {"gitTree": tree}}],
        "predicateType": TEST_RESULT,
        "predicate": {
            "result": "PASSED" if passed else "FAILED",
            "configuration": [{"name": name, "digest": {"sha256": digest}}],
            "passedTests": [name] if passed else [],
            "failedTests": [] if passed else [name],
            "log": tail,
        },
    }
    return sign_envelope(statement, key)


def approve(repo: Path, rev: str, base: str, name: str, key: Ed25519PrivateKey) -> dict:
    policy = load_policy(repo, base)
    check = next((c for c in policy.checks if c.name == name), None)
    if check is None:
        raise SystemExit(f"check {name!r} is not in the base policy")
    digest = definition_digest(repo, rev, check.definition)
    statement = {
        "_type": STATEMENT_TYPE,
        "subject": [{"name": name, "digest": {"sha256": digest}}],
        "predicateType": APPROVAL,
        "predicate": {"check": name},
    }
    return sign_envelope(statement, key)


# --------------------------------------------------------------------------
# history: rewritten commits and changed authors

def commits(repo: Path, base: str, head: str) -> list[dict]:
    fmt = "%H%x1f%T%x1f%P%x1f%an%x1f%ae%x1f%cn%x1f%ce%x1f%s"
    out = git(repo, "log", "--reverse", f"--format={fmt}", f"{base}..{head}")
    rows = []
    for line in out.splitlines():
        h, t, p, an, ae, cn, ce, s = line.split("\x1f")
        rows.append({"commit": h, "tree": t, "parents": p.split(), "author": an,
                     "author_email": ae, "committer": cn, "committer_email": ce,
                     "subject": s})
    return rows


def history_findings(repo: Path, base: str, head: str, previous: str | None,
                     identities: dict[str, str]) -> list[str]:
    """Findings that block a merge.  A difference between author and committer is
    ordinary (rebases, merges made on a forge) and is not reported; what blocks is
    history that was rewritten under a branch, and above all a commit replaced by
    one with the same content and a different author."""
    found = []
    if previous:
        ok = subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", previous, head],
                            capture_output=True).returncode == 0
        if not ok:
            found.append(f"history rewritten: {previous[:10]} is not an ancestor of {head[:10]}")
            old = {(c["tree"], c["subject"]): c for c in commits(repo, base, previous)}
            for c in commits(repo, base, head):
                o = old.get((c["tree"], c["subject"]))
                if o and o["commit"] != c["commit"] and o["author_email"] != c["author_email"]:
                    found.append(f"{c['commit'][:10]} replaces {o['commit'][:10]} with the same "
                                 f"content and a different author ({o['author_email']} -> "
                                 f"{c['author_email']})")
    return found


# --------------------------------------------------------------------------
# verify

def verify(repo: Path, candidate: str, base: str, receipts: list[dict],
           approvals: list[dict], previous: str | None = None) -> tuple[bool, list[str]]:
    policy = load_policy(repo, base)
    tree = tree_of(repo, candidate)
    authors = {c["author_email"] for c in commits(repo, base, candidate)}
    author_ids = {policy.identities.get(e, e) for e in authors}
    reasons: list[str] = []
    ok = True

    approved_by_review: dict[str, set[str]] = {}
    for env in approvals:
        trusted = {k: v for k, (v, _) in policy.approvers.items()}
        st, kid, problem = open_envelope(env, trusted)
        if st is None:
            reasons.append(f"approval ignored: {problem}")
            continue
        identity = policy.approvers[kid][1]
        if st.get("predicateType") != APPROVAL:
            reasons.append("approval ignored: not a definition approval")
            continue
        if identity in author_ids:
            reasons.append(f"approval ignored: approver {identity} is an author of the change")
            continue
        subj = st["subject"][0]
        approved_by_review.setdefault(subj["name"], set()).add(subj["digest"]["sha256"])

    for check in policy.checks:
        digest = definition_digest(repo, candidate, check.definition)
        if digest in check.approved:
            where = "base policy"
        elif digest in approved_by_review.get(check.name, set()):
            where = "independent approval"
        else:
            ok = False
            reasons.append(f"{check.name}: definition {digest[:12]} is not approved "
                           f"(the check's files changed and no one but the author approved them)")
            continue
        good = None
        for env in receipts:
            st, kid, problem = open_envelope(env, policy.runners)
            if st is None:
                continue
            if st.get("predicateType") != TEST_RESULT:
                continue
            cfg = st["predicate"].get("configuration", [{}])[0]
            if cfg.get("name") != check.name:
                continue
            if st["subject"][0]["digest"].get("gitTree") != tree:
                reasons.append(f"{check.name}: receipt from {kid} is for another tree")
                continue
            if cfg.get("digest", {}).get("sha256") != digest:
                reasons.append(f"{check.name}: receipt ran a different check definition")
                continue
            if st["predicate"].get("result") != "PASSED":
                reasons.append(f"{check.name}: the runner recorded FAILED on this tree")
                continue
            good = kid
            break
        if good is None:
            ok = False
            untrusted = [open_envelope(e, policy.runners)[2] for e in receipts]
            extra = "; ".join(sorted({u for u in untrusted if u}))
            reasons.append(f"{check.name}: no passing receipt from a policy runner for tree "
                           f"{tree[:12]}" + (f" ({extra})" if extra else ""))
        else:
            reasons.append(f"{check.name}: passed on {tree[:12]}, definition approved by "
                           f"{where}, signed by runner {good}")

    for f in history_findings(repo, base, candidate, previous, policy.identities):
        ok = False
        reasons.append("history: " + f)
    return ok, reasons


# --------------------------------------------------------------------------
# command line

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="thiele-gate", description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    k = sub.add_parser("keygen"); k.add_argument("out", type=Path)
    d = sub.add_parser("digest"); d.add_argument("--repo", type=Path, default=Path("."))
    d.add_argument("--base", default="origin/main"); d.add_argument("rev")
    r = sub.add_parser("run"); r.add_argument("--repo", type=Path, default=Path("."))
    r.add_argument("--base", default="origin/main"); r.add_argument("--key", type=Path, required=True)
    r.add_argument("--check", required=True); r.add_argument("rev"); r.add_argument("--out", type=Path)
    a = sub.add_parser("approve"); a.add_argument("--repo", type=Path, default=Path("."))
    a.add_argument("--base", default="origin/main"); a.add_argument("--key", type=Path, required=True)
    a.add_argument("--check", required=True); a.add_argument("rev"); a.add_argument("--out", type=Path)
    v = sub.add_parser("verify"); v.add_argument("--repo", type=Path, default=Path("."))
    v.add_argument("--base", default="origin/main"); v.add_argument("rev")
    v.add_argument("--receipt", type=Path, action="append", default=[])
    v.add_argument("--approval", type=Path, action="append", default=[])
    v.add_argument("--previous", help="the branch head before this push, to detect rewrites")
    h = sub.add_parser("history"); h.add_argument("--repo", type=Path, default=Path("."))
    h.add_argument("--base", default="origin/main"); h.add_argument("--previous", required=True)
    h.add_argument("rev")
    args = ap.parse_args(argv)

    if args.cmd == "keygen":
        key = Ed25519PrivateKey.generate()
        args.out.write_bytes(key.private_bytes(serialization.Encoding.PEM,
                                               serialization.PrivateFormat.PKCS8,
                                               serialization.NoEncryption()))
        print(json.dumps({"keyid": keyid(key.public_key()),
                          "public_key": public_b64(key.public_key())}))
        return 0
    if args.cmd == "digest":
        policy = load_policy(args.repo, args.base)
        print(json.dumps({"tree": tree_of(args.repo, args.rev),
                          "definitions": {c.name: definition_digest(args.repo, args.rev, c.definition)
                                          for c in policy.checks}}, indent=2))
        return 0
    if args.cmd in ("run", "approve"):
        fn = run_check if args.cmd == "run" else approve
        env = fn(args.repo, args.rev, args.base, args.check, load_private(args.key))
        text = json.dumps(env, indent=2)
        if args.out:
            args.out.write_text(text)
        else:
            print(text)
        return 0
    if args.cmd == "verify":
        ok, reasons = verify(args.repo, args.rev, args.base,
                             [json.loads(p.read_text()) for p in args.receipt],
                             [json.loads(p.read_text()) for p in args.approval],
                             args.previous)
        for line in reasons:
            print(line)
        print("MERGE: ALLOWED" if ok else "MERGE: REFUSED")
        return 0 if ok else 1
    if args.cmd == "history":
        policy = load_policy(args.repo, args.base)
        found = history_findings(args.repo, args.base, args.rev, args.previous, policy.identities)
        for line in found:
            print(line)
        return 1 if found else 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
