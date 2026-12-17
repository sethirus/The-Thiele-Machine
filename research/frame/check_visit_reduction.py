"""Check the reduction only. The two cited PSPACE theorems are separate obligations."""
import argparse
from pathlib import Path
import subprocess
import sys

from .check_noise import HERE, LEAN
from .check_tree_stocks import SOURCES, scan


def conference(path):
    _, _, _, digest, anchors = SOURCES[0]
    scan(path.read_bytes(), digest, [
        *anchors,
        (12, "Theorem 5. For any fixed positive integer K it is PSPACE-complete to decide "
             "whether a single-sink DAG G with fan-in 2 has (standard or reversible) "
             "pebbling price at most s or at least s + K"),
        (12, "Theorem 6. Given single-sink DAGs"),
        (12, "RPeb R(G1 , G2 ) = RPeb (G1 ) + RPeb (G2 ) + 1"),
    ])


def replay():
    source = HERE / "VisitReduction.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(HERE), str(source)],
                            cwd=LEAN, check=True, text=True, capture_output=True)
    names = ("bound", "ready", "left", "right", "project", "keep", "fill", "reduction",
             "undo", "extra", "gap", "productPrice")
    expected = []
    for name in names:
        axioms = ("propext, Quot.sound" if name in {"ready", "left", "right"}
                  else "propext, Classical.choice, Quot.sound")
        expected.append(f"'VisitReduction.{name}' depends on axioms: [{axioms}]")
    if result.stdout.splitlines() != expected:
        raise ValueError(f"Unexpected reduction report: {result.stdout}")
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--require-passes",
                    "tests/test_visit_reduction.py"], cwd=HERE.parents[1], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, help="Author copy of the 2015 conference paper")
    args = parser.parse_args()
    if args.pdf:
        conference(args.pdf)
    replay()
