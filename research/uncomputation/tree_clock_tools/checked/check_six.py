"""Rebuild the height-six, nine-slot certificates from source in a fresh directory."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

from nine_slots import generate

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    with TemporaryDirectory(prefix="tree-six-") as directory:
        build_meter(directory)
        work = Path(directory)
        generate(work)
        modules = []
        for name, reports in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Fast", 17),
            ("Crossing", 1), ("Quick", 1), ("Join", 1), ("Five", 1), ("Prices", 1),
            ("NoReturn", 1), ("Visit", 1), ("Sides", 1), ("Slips9", 0), ("Six", 1),
        ):
            src = work / (name + ".v")
            if name not in {"Sides", "Slips9"}:
                copyfile(FLOORS if name == FLOORS.stem else HERE / src.name, src)
            print("Checking", name, flush=True)
            out = run(["coqc", "-q", "-noglob", src.name], cwd=work, check=True,
                      text=True, stdout=PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * reports:
                raise RuntimeError(f"Unexpected assumptions in {name}\n{out}")
            modules.append(name)
        print("Checking all modules and dependencies", flush=True)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Height six, nine slots. First visit 531. No clean finish.")


if __name__ == "__main__":
    main()
