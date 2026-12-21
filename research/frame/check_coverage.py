"""Replay for COVERAGE: every original claim in the book and the research notes has an owner.

1. scripts/coverage.py splits the book's chapters and appendices and every research note into
   sentences and requires a record in docs/coverage for each. A record names register IDs,
   the Sources review, a checked arithmetic expression or the label story, and every ID must
   exist in the inventory. Any edit to a sentence changes its key, so the check fails until
   the sentence is read again.
2. research/frame/coverage_figures.py recomputes the printed figures that no other review
   carries.
3. tests/test_clock_comparison.py and research/frame/growth/check.py check the comparison and
   pole notes the records point to.
4. scripts/proof_links.py maps every proof file to the obligations that pin it, with the
   supplements listed by name, so each active proof tree has an owner.
5. Every active Coq and Lean file outside archive/ is scanned for unproved steps: Axiom,
   Conjecture, Admitted and the admit tactic, Parameter outside a module type, Variable or
   Hypothesis outside a section, and in Lean sorry and axiom. The core corpus under coq/ is also
   covered by the assumption receipt; this scan reaches the research and book proofs.

Prints COVERAGE when all five pass.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def run(*command):
    done = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
    if done.returncode:
        sys.stderr.write(done.stdout[-2000:] + done.stderr[-2000:])
        raise SystemExit(f"failed: {' '.join(command)}")
    return done.stdout


def unproved_steps():
    found = []
    for name in run("git", "ls-files", "*.v", "*.lean").split():
        if not name.startswith("archive/"):
            found += scan(name, (ROOT / name).read_text(encoding="utf-8", errors="replace"))
    return found


def scan(name, text):
    """Unproved steps in one Coq or Lean file."""
    found = []
    if name.endswith(".lean"):
        text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
        text = re.sub(r"--[^\n]*", " ", text)
        for m in re.finditer(r"\bsorry\b|^\s*(?:private\s+)?axiom\b", text, flags=re.M):
            found.append(f"{name}: {m.group(0).strip()}")
        return found
    while True:  # Coq comments nest
        stripped = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", " ", text, flags=re.S)
        if stripped == text:
            break
        text = stripped
    text = re.sub(r'"(?:[^"]|"")*"', '""', text)
    stack = []
    for line in text.splitlines():
        words = line.split()
        head = words[0] if words else ""
        if head == "Section" or (head == "Module" and len(words) > 1 and words[1] != "Type"
                                 and ":=" not in line):
            stack.append("section" if head == "Section" else "module")
        elif head == "Module" and len(words) > 1 and words[1] == "Type":
            stack.append("type")
        elif head == "End" and stack:
            stack.pop()
        if re.match(r"\s*(Axiom|Axioms|Conjecture)\b", line) or re.search(r"\bAdmitted\s*\.", line) \
                or re.search(r"(?<![\w.'])admit\s*[.;]", line):
            found.append(f"{name}: {line.strip()[:80]}")
        elif re.match(r"\s*Parameters?\b", line) and "type" not in stack:
            found.append(f"{name}: {line.strip()[:80]}")
        elif re.match(r"\s*(Variables?|Hypothes[ie]s|Context)\b", line) and "section" not in stack \
                and "type" not in stack:
            found.append(f"{name}: {line.strip()[:80]}")
    return found


def main():
    steps = unproved_steps()
    if steps:
        raise SystemExit("unproved steps:\n  " + "\n  ".join(steps))
    summary = run(sys.executable, "-m", "scripts.coverage").strip().splitlines()[-1]
    if not summary.endswith(" 0 problems"):
        raise SystemExit(f"coverage: {summary}")
    if not run(sys.executable, "research/frame/coverage_figures.py").strip().endswith("coverage figures: ok"):
        raise SystemExit("coverage figures did not finish")
    run(sys.executable, "-m", "pytest", "-q", "tests/test_clock_comparison.py")
    run(sys.executable, "research/frame/growth/check.py")
    run(sys.executable, "scripts/proof_links.py")
    print(summary, file=sys.stderr)
    print("COVERAGE")


if __name__ == "__main__":
    main()
