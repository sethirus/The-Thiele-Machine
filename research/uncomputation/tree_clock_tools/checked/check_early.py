"""Recheck legal early lifts, then the separate arithmetic of the handoff."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    modules = ((FLOORS, 7), (HERE / "Early.v", 2),
               (HERE / "Weave.v", 2), (HERE / "Hills.v", 1),
               (HERE / "Match.v", 4), (HERE / "Finish.v", 5))
    with TemporaryDirectory(prefix="tree-lift-") as work:
        for src, count in modules:
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Early", "Finish"],
            cwd=work, check=True)
    print("Checked early lifts on place-once plays and the load comparison under the stated handoff rules.")


if __name__ == "__main__":
    main()
