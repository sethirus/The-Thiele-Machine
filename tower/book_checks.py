"""The book's own checks, run as a tower of four levels.

Level 0  one point for every file in monograph/checks that needs nothing built:
         a proof file compiles alone and closed (only the real-number axioms the
         book allows); a Python check exits 0 and reports "failures: 0".  Also
         "the kernel builds" (make -C coq, which builds minimal/ too).
Level 1  the proof files in monograph/checks that import the built tree.  Each
         stands on "the kernel builds", so a fresh clone builds before it reads.
Level 2  the ledger in the book and the proof map have the same rows, and every
         cited proof name is declared (the repo's own tests/test_book_ledger.py).
Level 3  "the book's checks hold".  It can be claimed only when all the rest is
         shut for the files as they are now.

Proof files in monograph/checks are compiled in a temporary folder, the same way
tests/test_book_checks.py does it.  The kernel is built in place by its own make.  Receipts are kept under build/tower/,
so a second run re-does only what changed.

usage: python3 tower/book_checks.py [--repo DIR] [--checks DIR] [--receipts FILE] [--raw]
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from engine import Engine, Unsettled  # noqa: E402

REAL_NUMBER_AXIOMS = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}
QUIET = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def folder_digest(folder, ending):
    """One digest for every file with this ending under a folder."""
    total = hashlib.sha256()
    for where, _, names in sorted(os.walk(folder)):
        for name in sorted(names):
            if name.endswith(ending):
                path = os.path.join(where, name)
                total.update(os.path.relpath(path, folder).encode())
                with open(path, "rb") as f:
                    total.update(hashlib.sha256(f.read()).digest())
    return total.hexdigest()


def without_comments(text):
    """A Coq file's text with every comment replaced by one space.

    Comments nest. A string inside a comment is still a string, so a close-comment mark inside it does not count.
    Comment marks inside a string in the code are just text. If a comment or a string is left open at the end, the
    text is handed back whole behind a marker, so a broken file can never look like a good one.
    """
    out = []; i = 0; n = len(text); depth = 0; in_string = False
    while i < n:
        c = text[i]
        if in_string:
            if depth == 0:
                out.append(c)
            if c == '"':
                if i + 1 < n and text[i + 1] == '"':      # a doubled quote is a quote inside the string
                    if depth == 0:
                        out.append('"')
                    i += 2
                    continue
                in_string = False
            i += 1
        elif c == '"':
            in_string = True
            if depth == 0:
                out.append(c)
            i += 1
        elif text.startswith("(*", i):
            if depth == 0:
                out.append(" ")
            depth += 1; i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1; i += 2
        else:
            if depth == 0:
                out.append(c)
            i += 1
    if depth or in_string:
        return "\0LEFT OPEN\0" + text
    return "".join(out)


def first_line(command):
    out = subprocess.run(command, capture_output=True, text=True)
    return (out.stdout or out.stderr).splitlines()[0]


def proof_check(name, minimal):
    def check(text, coq, *rest):
        with tempfile.TemporaryDirectory() as folder:
            work = os.path.join(folder, name)
            with open(work, "w", encoding="utf-8") as f:
                f.write(text)
            out = subprocess.run(
                ["bash", "-c", 'ulimit -v 4000000; exec timeout 580 coqc -Q "$1" Minimal "$2"',
                 "_", minimal, work], capture_output=True, text=True)
        if out.returncode != 0:
            return False, (out.stdout + out.stderr)[-600:]
        for block in out.stdout.split("Axioms:")[1:]:
            names = set(re.findall(r"^([A-Za-z_][\w.']*)(?= :|\n[ \t]+:)", block, flags=re.M))
            if not names <= REAL_NUMBER_AXIOMS:
                return False, "axioms not allowed: %s" % sorted(names - REAL_NUMBER_AXIOMS)
        return True, "compiles closed"
    return check


def python_check(name):
    def check(text, python):
        with tempfile.TemporaryDirectory() as folder:
            with open(os.path.join(folder, name), "w", encoding="utf-8") as f:
                f.write(text)
            out = subprocess.run(["timeout", "280", sys.executable, name], cwd=folder,
                                 capture_output=True, text=True, env=QUIET)
        if out.returncode != 0:
            return False, out.stderr[-600:]
        counts = [int(n) for n in re.findall(r"failures: (\d+)", out.stdout)]
        if not counts or any(counts):
            return False, out.stdout[-600:]
        return True, "failures: 0"
    return check


def kernel_builds(repo):
    def check(*below):
        out = subprocess.run(["bash", "-c", "ulimit -v 4000000; exec timeout 2400 make -C coq -j1"],
                             cwd=repo, capture_output=True, text=True)
        return out.returncode == 0, "builds" if out.returncode == 0 else (out.stdout + out.stderr)[-700:]
    return check


def ledger_check(repo):
    def check(*below):
        out = subprocess.run(
            ["timeout", "580", sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
             "tests/test_book_ledger.py"], cwd=repo, capture_output=True, text=True, env=QUIET)
        last = (out.stdout.strip().splitlines() or ["no output"])[-1]
        return out.returncode == 0, last if out.returncode == 0 else out.stdout[-900:]
    return check


def build(repo, checks, strip=True):
    e = Engine()
    minimal = os.path.join(repo, "minimal")
    e.input("coqc", first_line(["coqc", "--version"]))
    e.input("python", sys.version.split()[0])
    e.input("minimal folder", folder_digest(minimal, ".v"))
    e.input("coq folder", folder_digest(os.path.join(repo, "coq"), ".v"))
    e.input("the book", read(os.path.join(repo, "monograph", "monograph.tex")))
    e.input("the ledger test", read(os.path.join(repo, "tests", "test_book_ledger.py")))
    e.input("proof_map.md", read(os.path.join(checks, "proof_map.md")))
    e.point("the kernel builds", 0, ["coq folder", "minimal folder", "coqc"], check=kernel_builds(repo))
    level0 = []
    for name in sorted(os.listdir(checks)):
        if not name.endswith((".v", ".py")):
            continue
        text = read(os.path.join(checks, name))
        if name.endswith(".v") and strip:
            # the bucket "the same file but for its comments": the point is keyed by the file with comments taken out,
            # and that is also what gets compiled. An edit to comments alone leaves the point shut.
            e.input("code of " + name, without_comments(text))
            stands = ["code of " + name, "coqc"]
        elif name.endswith(".v"):
            e.input("text of " + name, text)
            stands = ["text of " + name, "coqc"]
        else:
            e.input("text of " + name, text)
        if name.endswith(".v"):
            if re.search(r"\bMinimal\.", text):
                # it reads the built tree, so it stands on the point that builds it
                e.point(name, 1, stands + ["minimal folder", "the kernel builds"], check=proof_check(name, minimal))
            else:
                e.point(name, 0, stands, check=proof_check(name, minimal))
        else:
            e.point(name, 0, ["text of " + name, "python"], check=python_check(name))
        level0.append(name)
    e.point("ledger and proof map agree", 2,
            level0 + ["the book", "proof_map.md", "the ledger test", "coq folder", "python"],
            check=ledger_check(repo))
    e.point("the book's checks hold", 3, ["ledger and proof map agree"],
            check=lambda ledger: (True, "%d check files shut; ledger test: %s" % (len(level0), ledger)))
    return e


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", default=ROOT)
    parser.add_argument("--checks", default=None)
    parser.add_argument("--receipts", default=None)
    parser.add_argument("--raw", action="store_true", help="key proof files by their exact text, comments and all")
    args = parser.parse_args()
    if args.receipts is None:
        args.receipts = os.path.join(ROOT, "build", "tower", "book_checks.raw.receipts" if args.raw else "book_checks.receipts")
    os.makedirs(os.path.dirname(os.path.abspath(args.receipts)), exist_ok=True)
    checks = args.checks or os.path.join(args.repo, "monograph", "checks")
    start = time.time()
    e = build(args.repo, checks, strip=not args.raw)
    if os.path.exists(args.receipts):
        print("receipts taken back, dropped:", e.load(args.receipts))
    stale = [name for name, level, status in e.report() if status != "SHUT"]
    print("not shut before this run: %d of %d points" % (len(stale), len(e.report())))
    try:
        receipt = e.settle("the book's checks hold")
        print("VERDICT:", receipt.value)
        code = 0
    except Unsettled as stop:
        print("VERDICT: NOT SETTLED. Stopped by:", repr(stop.result)[:900])
        print("not shut:", ", ".join(stop.open))
        code = 1
    e.save(args.receipts)
    ran = [(n, e.runs(n)) for n, _, _ in e.report() if e.runs(n)]
    print("checks run this time: %d" % len(ran))
    for name, count in ran[:12]:
        print("   ", name)
    if len(ran) > 12:
        print("    ... and %d more" % (len(ran) - 12))
    print(e.bill_text())
    print("all shut:", e.all_shut(), "  seconds: %.1f" % (time.time() - start))
    return code


if __name__ == "__main__":
    sys.exit(main())
