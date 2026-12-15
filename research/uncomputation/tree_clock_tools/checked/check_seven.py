"""Check all the dependencies of the ten-slot height-seven theorem from source."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

from check_ten import compile_module, ten
from make_bounds import generate as layers
from nine_slots import generate as sides


def main():
    with TemporaryDirectory(prefix="tree-seven-") as directory:
        build_meter(directory)
        work = Path(directory)
        modules = ten(work)
        sides(work)
        for cap, columns in [(8, 5), (9, 6)]:
            layers(work, 5, cap, columns)
            modules.append(compile_module(work, f"Lower5_{cap}", 1, generated=True))
        for name, count in [
            ("Nine", 1), ("Prices", 1), ("NoReturn", 1), ("Visit", 1),
            ("Sides", 1), ("Slips9", 0), ("Six", 1), ("Spare", 1), ("Reserve", 1),
            ("Handoff", 2), ("Recover", 1), ("Watch", 1), ("Seven", 1),
            ("Room7", 1), ("Budget", 1),
        ]:
            modules.append(compile_module(work, name, count, name in {"Sides", "Slips9"}))
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Height seven, visit. Minimum stock 10. Minimum time at that stock 1534.")
        print("At height six, restricting the first cleanup to eight loses at least 89 moves.")


if __name__ == "__main__":
    main()
