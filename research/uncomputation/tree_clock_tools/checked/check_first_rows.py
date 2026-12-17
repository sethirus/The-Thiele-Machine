"""Check both printed endpoints on one and two forks of the complete tree."""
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
    with TemporaryDirectory(prefix="first-rows-") as directory:
        work = Path(directory)
        build_meter(work)
        generate(work, 2, 4, 2)
        modules = [compile_module(work, name, count, name == "Lower2_4")
                   for name, count in ((FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2),
                                       ("Fast", 17), ("Five", 1), ("Lower2_4", 1),
                                       ("FirstRows", 3))]
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)


if __name__ == "__main__":
    main()
