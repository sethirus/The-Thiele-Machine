"""Check the reduction only. The two cited PSPACE theorems are separate obligations."""
import subprocess
import sys

from .check_noise import HERE, LEAN


def replay():
    source = HERE / "VisitReduction.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(HERE), str(source)],
                            cwd=LEAN, check=True, text=True, capture_output=True)
    names = ("bound", "ready", "left", "right", "project", "keep", "fill", "reduction")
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
    replay()
