"""Compile the sharp delivery bound from source and check every assumption report."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
REPORTS = {
    "MixedPort": ("probability", "lamp", "split", "rearrange", "column", "bound",
                  "attain", "sharp", "reading"),
    "MixedBasis": ("cost", "agrees", "rows", "cols", "live", "delivery"),
}


def verify(module, output):
    expected = [f"'{module}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in REPORTS[module]]
    if output.splitlines() != expected:
        raise ValueError(f"{module}: unexpected assumptions or missing proof\n{output}")


def main():
    with tempfile.TemporaryDirectory(prefix="mixed-delivery-") as tmp:
        for module in REPORTS:
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=dict(os.environ, LEAN_PATH=tmp), text=True, stdout=subprocess.PIPE,
            )
            if result.returncode:
                raise RuntimeError(result.stdout)
            verify(module, result.stdout)
            print(f"{module} checked {len(REPORTS[module])} reports.")


if __name__ == "__main__":
    main()
