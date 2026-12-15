"""Check height-six constructions with ten, eleven and twelve pennies."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    with TemporaryDirectory(prefix="tree-routes-") as directory:
        build_meter(directory)
        work = Path(directory)
        modules = []
        for name, reports in (
            (FLOORS.stem, 8), ("Fast", 17),
            ("Both", 2), ("Eleven", 1), ("Twelve", 1), ("Visits", 2),
        ):
            src = work / (name + ".v")
            copyfile(FLOORS if name == FLOORS.stem else HERE / src.name, src)
            print("Checking", name, flush=True)
            out = run(["coqc", "-q", "-noglob", src.name], cwd=work, check=True,
                      text=True, stdout=PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * reports:
                raise RuntimeError(f"Unexpected assumptions in {name}\n{out}")
            modules.append(name)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Height six. Checked first visits in 369 and 344, a visit in 402 and clean finishes in 1001, 783 and 723.")


if __name__ == "__main__":
    main()
