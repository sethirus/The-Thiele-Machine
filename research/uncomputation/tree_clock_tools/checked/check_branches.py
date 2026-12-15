"""Rebuild both directions of the move schedule and the placement handoff."""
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
    counts = {
        "ch22_tree_floors": 8, "TreeView": 2, "Fold": 2, "Crossing": 1, "Recover": 1,
        "Weave": 3, "Hills": 1, "Match": 4, "Branches": 5,
        "Early": 2, "Finish": 5, "Pending": 7, "Repay": 2,
    }
    with TemporaryDirectory(prefix="tree-branches-") as tmp:
        build_meter(tmp)
        for name, expected in counts.items():
            src = FLOORS if name == FLOORS.stem else HERE / (name + ".v")
            copyfile(src, Path(tmp) / src.name)
            print("Checking", name, flush=True)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=tmp,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Branches", "Repay"],
            cwd=tmp, check=True)
    print("Checked move projections, schedule realization, normalized counts and release.")


if __name__ == "__main__":
    main()
