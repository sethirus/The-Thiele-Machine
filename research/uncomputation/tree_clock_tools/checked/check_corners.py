"""Rebuild the executable compact tables from source and recheck them in the kernel."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent


def main():
    counts = {
        "ch22_tree_floors": 8, "TreeView": 2, "Fold": 2, "Crossing": 1,
        "Recover": 1, "Early": 2, "Fill": 4, "CleanFill": 2,
        "Weave": 3, "Hills": 1, "Match": 4, "Finish": 5, "Prune": 4,
        "Corners": 4, "Packed": 2, "Plan": 4, "Totals": 7, "Assign": 5,
        "Pending": 7, "Extract": 1, "Converse": 4,
        "Least": 1, "Speed": 1,
    }
    with TemporaryDirectory(prefix="tree-corners-") as tmp:
        build_meter(tmp)
        for name, expected in counts.items():
            folder = HERE.parents[3] / "monograph/checks" if name == "ch22_tree_floors" else HERE
            src = folder / (name + ".v")
            copyfile(src, Path(tmp) / src.name)
            print("Checking", name, flush=True)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=tmp,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *counts],
            cwd=tmp, check=True)
    print("Checked both directions for numbered plays at every positive height and minima through height seven.")


if __name__ == "__main__":
    main()
