"""Recheck the early-lift argument against the heap game's legal predicate."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    modules = ((FLOORS, 7), (HERE / "Early.v", 2))
    with TemporaryDirectory(prefix="tree-lift-") as work:
        for src, count in modules:
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Early"],
            cwd=work, check=True)
    print("Checked early lifts and the last parent toggle on place-once plays.")


if __name__ == "__main__":
    main()
