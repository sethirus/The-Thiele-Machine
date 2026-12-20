"""Replay every search behind the remark on what the search adds.

The remark (spec:wide-numbers) says the chapter's numbers between the two
floors come from whole-game searches. The check beside the chapter repeats
them for trees to height 5, triangles to height 5 and squares to side 5,
and on forty random graphs. The rows for height and side 6 on the tables
come from the labelled grid census, which is replayed here in full. The
tree rows at height 6 are the Coq-checked clocks of T35-ROOM, and the Coq
floors are those of the any-graph and wide-room reviews.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
KEY = "X:thiele_machine_math_spec:spec:wide-numbers"


def run(*command):
    return subprocess.run(command, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE).stdout


def main():
    wide = run(sys.executable, "monograph/checks/ch22_wide.py")
    if "failures: 0" not in wide:
        raise ValueError("The wide searches disagree with the chapter")
    grid = run(sys.executable, "research/uncomputation/decomposition/graphs/grid_clock.py")
    if "50 complete grid searches" not in grid:
        raise ValueError("The grid census did not finish")
    run(sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "tests/test_grid_clocks.py")
    print(KEY)


if __name__ == "__main__":
    main()
