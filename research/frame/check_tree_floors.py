"""Replay the two floors, the small-tree clocks and the least-room split.

Proposition spec:tree-floors and ledger row T35 rest on the floor proofs
in ch22_tree_floors.v, the card and peak proofs for heights three to six,
the room recursion and the split of (v). check_across.py compiles all of
them, including Divide.v, whose minimum_visit proves the split in the
least room at every height from two on. ch22_wide.py repeats the searches.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DIVIDE = ROOT / "research/uncomputation/tree_clock_tools/checked/Divide.v"
KEYS = ("L-T35", "X:thiele_machine_math_spec:spec:tree-floors")
STATEMENTS = (
    "Theorem minimum_visit h a : 2<=h ->\n ParentClock.least (ParentClock.visit h) a -> split (h-1) (a-2).",
    "Theorem before_jump j : j<=132 -> trade 132 j 136 137.",
)


def run(*command):
    return subprocess.run(command, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE).stdout


def main():
    source = DIVIDE.read_text(encoding="utf-8")
    for statement in STATEMENTS:
        if statement not in source:
            raise ValueError("Missing statement: " + statement.splitlines()[0])
    across = run(sys.executable, "research/uncomputation/tree_clock_tools/checked/check_across.py")
    if "T35-ROOM" not in across.split():
        raise ValueError("The least-room split did not replay")
    if "failures: 0" not in run(sys.executable, "monograph/checks/ch22_wide.py"):
        raise ValueError("The searches disagree with the chapter")
    for key in KEYS:
        print(key)


if __name__ == "__main__":
    main()
