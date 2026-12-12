"""The whole repo's gates as one tower.  Builds on book_checks.py.

Level 0  every file in monograph/checks that needs nothing built (a proof compiles alone and closed; a Python check
         reports zero failures); the kernel builds
Level 1  the check files that import the built tree; the book and the spec build with no Overfull lines
Level 2  the ledger and the proof map agree; the auditor finds nothing
Level 3  the book's checks hold
Level 4  the rest of the test suite passes (the two test files that repeat the levels below are not run again)
Level 5  "the repo holds": claimable only when everything under it is shut for the files as they are now

The repo is read and built in place the way its own commands do it (make, the auditor, pytest); the PDFs are built
in a temporary copy so the tracked PDFs are not rewritten.

usage: python3 tower/repo_tower.py [--repo DIR] [--receipts FILE] [--raw]     (or: make tower)
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from book_checks import build, read, folder_digest, first_line, QUIET, Unsettled  # noqa: E402


def all_files_digest(folder):
    total = hashlib.sha256()
    for where, _, names in sorted(os.walk(folder)):
        for name in sorted(names):
            path = os.path.join(where, name)
            total.update(os.path.relpath(path, folder).encode())
            with open(path, "rb") as f:
                total.update(hashlib.sha256(f.read()).digest())
    return total.hexdigest()


def tracked_tree(repo):
    """One edition for every tracked file as it is now: the commit, what differs from it, and any new file."""
    def git(*args):
        return subprocess.run(["git", *args], cwd=repo, capture_output=True).stdout
    total = hashlib.sha256(git("rev-parse", "HEAD"))
    total.update(hashlib.sha256(git("diff", "HEAD", "--binary")).digest())
    for name in sorted(n for n in git("ls-files", "--others", "--exclude-standard", "-z").split(b"\0") if n):
        total.update(name)
        with open(os.path.join(repo.encode(), name), "rb") as f:
            total.update(hashlib.sha256(f.read()).digest())
    return total.hexdigest()


def book_builds(repo):
    def check(*below):
        work = tempfile.mkdtemp(dir="/tmp")
        try:
            copy = os.path.join(work, "monograph")
            shutil.copytree(os.path.join(repo, "monograph"), copy)
            out = subprocess.run(["timeout", "1500", "bash", "build_monograph.sh"], cwd=copy,
                                 capture_output=True, text=True)
            if out.returncode != 0:
                return False, (out.stdout + out.stderr)[-700:]
            said = []
            for stem in ("monograph", "thiele_machine_math_spec"):
                log = open(os.path.join(copy, stem + ".log"), encoding="latin-1").read()
                over = log.count("Overfull")
                undefined = len(re.findall(r"undefined|multiply defined", log))
                pages = re.findall(r"Output written on .*?\((\d+) pages", log)
                if over or undefined or not pages:
                    return False, "%s: %d Overfull, %d undefined" % (stem, over, undefined)
                said.append("%s %s pages" % (stem, pages[-1]))
            return True, "; ".join(said) + "; no Overfull lines"
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return check


def auditor(repo):
    def check(*below):
        with tempfile.TemporaryDirectory(dir="/tmp") as work:
            report = os.path.join(work, "report.md")
            out = subprocess.run(["timeout", "900", sys.executable, "scripts/inquisitor.py", "--report", report],
                                 cwd=repo, capture_output=True, text=True, env=QUIET)
            text = open(report, encoding="utf-8").read() if os.path.exists(report) else ""
        counts = {k: int(v) for k, v in re.findall(r"^- (HIGH|MEDIUM|LOW): (\d+)", text, flags=re.M)}
        scanned = re.findall(r"Scanned: (\d+) Coq files", text)
        if out.returncode == 0 and counts and not any(counts.values()):
            return True, "no findings over %s proof files" % (scanned[0] if scanned else "?")
        found = re.findall(r"^- L\d+: \*\*(\w+)\*\*", text, flags=re.M)
        return False, "findings: %s %s" % (counts, sorted(set(found))[:6])
    return check


def whole_suite(repo):
    def check(*below):
        # The two test files left out are already points of this tower: test_book_checks.py is the check-file points
        # (each compiled or run the same way) and test_book_ledger.py is the ledger point. This point stands on both.
        out = subprocess.run(["timeout", "3300", sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
                              "--ignore=tests/test_book_checks.py", "--ignore=tests/test_book_ledger.py"],
                             cwd=repo, capture_output=True, text=True, env=QUIET)
        last = (out.stdout.strip().splitlines() or ["no output"])[-1]
        return out.returncode == 0, re.sub(r" in [\d.]+s.*", "", last) if out.returncode == 0 else out.stdout[-900:]
    return check


def build_all(repo, strip=True):
    checks = os.path.join(repo, "monograph", "checks")
    e = build(repo, checks, strip=strip)
    mono = os.path.join(repo, "monograph")
    e.input("checks folder", folder_digest(checks, ".v"))
    e.input("the auditor's script", read(os.path.join(repo, "scripts", "inquisitor.py")))
    e.input("the vacuity audit", read(os.path.join(repo, "artifacts", "vacuity_audit.json")))
    e.input("the math spec", read(os.path.join(mono, "thiele_machine_math_spec.tex")))
    e.input("the build script", read(os.path.join(mono, "build_monograph.sh")))
    e.input("figures and plates", all_files_digest(os.path.join(mono, "figs")) + all_files_digest(os.path.join(mono, "artwork")))
    e.input("pdflatex", first_line(["pdflatex", "--version"]))
    e.input("every tracked file", tracked_tree(repo))
    e.point("the book builds with no Overfull lines", 1,
            ["the book", "the math spec", "figures and plates", "the build script", "pdflatex"], check=book_builds(repo))
    e.point("the auditor finds nothing", 2,
            ["the kernel builds", "checks folder", "coq folder", "minimal folder", "the auditor's script",
             "the vacuity audit", "coqc"], check=auditor(repo))
    e.point("the whole test suite passes", 4,
            ["the book's checks hold", "the auditor finds nothing", "the book builds with no Overfull lines",
             "every tracked file", "python"], check=whole_suite(repo))
    e.point("the repo holds", 5, ["the whole test suite passes"],
            check=lambda suite: (True, "everything under this is shut; the suite said: " + suite))
    return e


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", default=os.path.dirname(HERE))
    parser.add_argument("--receipts", default=None)
    parser.add_argument("--raw", action="store_true", help="key proof files by their exact text, comments and all")
    args = parser.parse_args()
    if args.receipts is None:
        args.receipts = os.path.join(os.path.dirname(HERE), "build", "tower", "repo_tower.raw.receipts" if args.raw else "repo_tower.receipts")
    os.makedirs(os.path.dirname(os.path.abspath(args.receipts)), exist_ok=True)
    start = time.time()
    e = build_all(args.repo, strip=not args.raw)
    if os.path.exists(args.receipts):
        print("receipts taken back, dropped:", e.load(args.receipts))
    before = e.report()
    print("not shut before this run: %d of %d points" % (sum(1 for _, _, s in before if s != "SHUT"), len(before)))
    try:
        print("VERDICT:", e.settle("the repo holds").value)
        code = 0
    except Unsettled as stop:
        print("VERDICT: NOT SETTLED. Stopped by:", repr(stop.result)[:600])
        print("not shut:", ", ".join(stop.open))
        code = 1
    e.save(args.receipts)
    ran = [n for n, _, _ in e.report() if e.runs(n)]
    print("checks run this time: %d" % len(ran))
    for name in ran[:14]:
        print("   ", name)
    print(e.bill_text())
    print("all shut:", e.all_shut(), "  seconds: %.1f" % (time.time() - start))
    return code


if __name__ == "__main__":
    sys.exit(main())
