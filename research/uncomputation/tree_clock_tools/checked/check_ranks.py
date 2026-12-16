"""Rebuild the high-list compression theorem against Crossing.fit."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

if __package__:
    from .check_ten import FLOORS, compile_module
else:
    from check_ten import FLOORS, compile_module


def main():
    with TemporaryDirectory(prefix="tree-ranks-") as directory:
        build_meter(directory)
        work = Path(directory)
        modules = [(FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2),
                   ("Crossing", 1), ("Ranks", 5), ("Weave", 3),
                   ("Hills", 1), ("Match", 4), ("Finish", 5), ("Climb", 4),
                   ("Pairs", 3), ("Rounding", 6), ("Shortage", 2), ("Twin", 1)]
        for name, reports in modules:
            compile_module(work, name, reports)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", "Ranks", "Climb", "Pairs", "Rounding", "Shortage", "Twin"],
            cwd=work, check=True)
    print("Checked discounted fit, largest partner, inversion exact prefix width, paired prices, rounded offers, load-dependent comparisons and sharp equal-length shortage.")


if __name__ == "__main__":
    main()
