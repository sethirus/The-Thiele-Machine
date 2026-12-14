"""Check the deductions of draft 91d, including the conditional lifetime bound."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
# Dependency order. No compiled file from a previous research run is needed.
THEOREMS = {
    "Spill": ("effects", "negative", "balance", "loss", "monotone", "bounded",
              "retained", "advantage"),
    "PairTest": ("pt_one", "pairing", "channel", "local_loss", "fair_erase", "wash",
                 "swap", "square", "proj", "proj_bounds", "limits", "score", "starting",
                 "safe_two", "stays", "two_readings", "budget"),
    "Labels": ("pos", "entries", "weight", "state", "pairing", "unit", "cell", "through", "same"),
    "Events": ("event", "half", "telescope", "phases", "scaled"),
    "TwoBudgets": ("tilt", "mirror", "accumulate", "spill", "logarithmic", "upper"),
    "Majority": ("base_range", "blocks", "pairing", "paired", "notes", "mass", "tail"),
    "Vote": ("layer", "mixture", "orthogonal", "exchange", "read", "coherent", "wrong", "probability"),
    "Joined": ("at_most", "payment", "ceiling", "upper"),
}


def main():
    with TemporaryDirectory(prefix="phase-proof-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, names in THEOREMS.items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            expected = [f"'{module}.{name}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]" for name in names]
            if result.returncode or result.stdout.splitlines() != expected:
                raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)
            print(f"{module} checked {', '.join(names)}.", flush=True)
    print("The local matrix premises and the quantum construction remain open.")


if __name__ == "__main__":
    main()
