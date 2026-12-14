"""Re-elaborate the scalar, majority and sign loss calculations of draft 91d."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
THEOREMS = {
    "Spill": ("effects", "negative", "balance", "loss", "monotone", "bounded",
              "retained", "advantage"),
    "TwoBudgets": ("tilt", "mirror", "accumulate", "spill", "logarithmic", "upper"),
    "Majority": ("base_range", "blocks", "pairing", "paired", "notes", "mass", "tail"),
}


def main():
    for module, names in THEOREMS.items():
        result = subprocess.run(
            ["lake", "env", "lean", str(HERE / f"{module}.lean")],
            cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True,
        )
        expected = [f"'{module}.{name}' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]" for name in names]
        if result.stdout.splitlines() != expected:
            raise RuntimeError("Unexpected proof report:\n" + result.stdout)
        print(f"{module} checked {', '.join(names)}.")
    print("The matrix comparison and the quantum implementation remain open.")


if __name__ == "__main__":
    main()
