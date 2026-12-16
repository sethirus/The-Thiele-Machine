"""Check the split at stock h+3, including its finite starting obstruction."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
    from .check_ten import FLOORS, compile_module
    from .make_bounds import generate
else:
    from certification import build_meter
    from check_ten import FLOORS, compile_module
    from make_bounds import generate


def main():
    with TemporaryDirectory(prefix="tree-across-") as directory:
        work = Path(directory)
        build_meter(work)
        generate(work, 5, 7, 4, exclude=True)
        modules = []
        for name, count in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Crossing", 1),
            ("Recover", 1), ("Watch", 1), ("Exchange", 10), ("Lower5_7", 2),
            ("Across", 2),
        ):
            modules.append(compile_module(work, name, count, name == "Lower5_7"))
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
    print("For h >= 7 at h+3 places, visiting by the deadline is equivalent "
          "to fitting both child optima and the final placement.")


if __name__ == "__main__":
    main()
