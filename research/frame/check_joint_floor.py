"""Rebuild the exact comparison used in section 5 of the memory paper."""
import os
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from .check_two_budgets import HERE, LEAN, SITE, THEOREMS
else:
    from check_two_budgets import HERE, LEAN, SITE, THEOREMS


def check_report(module, output):
    names = (("least", "positive", "reserve", "paper") if module == "JointFloor" else THEOREMS[module])
    expected = [f"'{module}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    if output.splitlines() != expected:
        raise ValueError(f"Unexpected proof report for {module}: {output}")


def replay():
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=LEAN, check=True)
    with tempfile.TemporaryDirectory(prefix="joint-test-") as tmp:
        for module in (*SITE, "JointFloor"):
            output = subprocess.check_output(
                ["lake", "env", "lean", "--root", str(HERE), "-o", str(Path(tmp) / f"{module}.olean"),
                 str(HERE / f"{module}.lean")],
                env=dict(os.environ, LEAN_PATH=tmp), cwd=LEAN, text=True)
            check_report(module, output)
            print(f"{module} checked", flush=True)


if __name__ == "__main__":
    replay()
