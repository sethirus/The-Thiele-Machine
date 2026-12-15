"""Recheck early lifts and the counts at placement boundaries on legal plays."""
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
    modules = ((FLOORS, 8), (HERE / "Early.v", 2),
               (HERE / "Weave.v", 3), (HERE / "Hills.v", 1),
               (HERE / "Match.v", 4), (HERE / "Finish.v", 5),
               (HERE / "Pending.v", 7), (HERE / "Repay.v", 2))
    with TemporaryDirectory(prefix="tree-lift-") as work:
        build_meter(work)
        for src, count in modules:
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Repay"],
            cwd=work, check=True)
    print("Checked early lifts on place-once plays, the subtree handoff counts and legal release of pending sites.")


if __name__ == "__main__":
    main()
