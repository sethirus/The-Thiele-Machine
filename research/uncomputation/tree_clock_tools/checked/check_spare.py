"""Check the nine-slot finish cap and the ten-slot visit one level up."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

from check_ten import FLOORS, compile_module
from nine_slots import generate


def main():
    with TemporaryDirectory(prefix="tree-spare-") as directory:
        build_meter(directory)
        work = Path(directory)
        generate(work)
        modules = []
        for name, reports in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Fast", 17),
            ("Crossing", 1), ("Quick", 1), ("Join", 1), ("Five", 1), ("Prices", 1),
            ("NoReturn", 1), ("Visit", 1), ("Sides", 1), ("Slips9", 0), ("Six", 1),
            ("Spare", 1), ("Reserve", 1), ("Both", 2), ("Handoff", 2),
        ):
            modules.append(compile_module(work, name, reports, name in {"Sides", "Slips9"}))
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Nine slots, finish with at most eight. Minimum 532.")
        print("Height seven in ten slots. Visit in 1534 moves, upper bound only.")


if __name__ == "__main__":
    main()
