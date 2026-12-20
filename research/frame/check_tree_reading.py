"""Replay every check behind the remark that reads the polynomial tree bound.

The remark (spec:tree-poly-reading) cites the two papers on tree pebbling,
the sum of the 2016 recurrence, the two-power bound, the Yokoyama Lab Lean
bound, the searched clocks for h=1..4, the three-link split counts and the
Coq play bound 3^(h-6)(2375+h) for 6<=h<=133.  Each piece is replayed here.
"""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
TOLL = ROOT / "monograph/checks/ch22_toll.v"
COST = ROOT / "coq/kernel/nfi/UniversalCertificationCost.v"
KEY = "X:thiele_machine_math_spec:spec:tree-poly-reading"
# The two statements the remark quotes, word for word from the Coq source.
STATEMENTS = (
    "Theorem a_tall_tree_is_done_in_this_many_moves : 6 <= h <= 133 ->\n"
    "  exists ms, gplay (tpreds h) (h + 4) [] ms 0 [1] /\\\n"
    "    length ms <= 3 ^ (h - 6) * (2375 + h).",
    "Theorem a_tree_is_done_without_a_merge_in_about_three_to_its_height : 6 <= h <= 133 ->\n"
    "  exists ms, gplay (tpreds h) (h + 4) [] ms 0 [1] /\\ length ms <= 4 * 3 ^ h.",
    "Theorem a_small_tree_is_done_without_a_merge : 2 <= h <= 5 ->",
)


def run(*command):
    return subprocess.run(command, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE).stdout


def main():
    # Sources by digest and page anchors, then the space and time theorems.
    stocks = run(sys.executable, "research/frame/check_tree_stocks.py", "--online")
    if "X:thiele_machine_math_spec:spec:tree-poly" not in stocks.split():
        raise ValueError("The polynomial bound did not replay")
    # Split counts, plays to height 9, recursion and bounds to height 300,
    # and the searched clocks 5, 17, 53, 155.
    run(sys.executable, "monograph/checks/ch22_wide.py")
    # The Lean bound from the other proof, by source digest.
    run(sys.executable, "research/frame/check_tree_comparison.py")
    source = TOLL.read_text(encoding="utf-8")
    for statement in STATEMENTS:
        if statement not in source:
            raise ValueError("Quoted theorem missing: " + statement.splitlines()[0])
    with TemporaryDirectory(prefix="tree-reading-") as path:
        for module in (COST, TOLL):
            copyfile(module, Path(path) / module.name)
            subprocess.run(["coqc", "-q", "-noglob", module.name], cwd=path, check=True,
                           stdout=subprocess.DEVNULL)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", COST.stem, TOLL.stem],
                       cwd=path, check=True)
    run(sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
        "tests/test_paper_clocks.py", "-k", "polynomial or source_change")
    print(KEY)


if __name__ == "__main__":
    main()
