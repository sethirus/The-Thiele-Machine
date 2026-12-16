"""Rebuild the sharing theorem and the height-six witness in a fresh directory."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FLOORS = ROOT / "monograph/checks/ch22_tree_floors.v"


def main():
    with TemporaryDirectory(prefix="sharing-") as work:
        build_meter(work)
        sources = ((FLOORS, 8), (HERE / "Thirteen.v", 5), (HERE / "Weave.v", 3),
                   (HERE / "NextTwo.v", 3), (HERE / "Peaks18.v", 1),
                   (HERE / "Loan17.v", 1))
        for source, count in sources:
            copyfile(source, Path(work) / source.name)
            print("Checking", source.name, flush=True)
            proof = run(["coqc", "-q", source.name], cwd=work, check=True,
                        text=True, stdout=PIPE)
            if proof.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"{source.name} unexpected assumptions report\n{proof.stdout}")
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *(source.stem for source, _ in sources)],
            cwd=work, check=True)
    print("Checked the sharing test and clean plays of 685 and 667 moves in 13 slots, 611 in 14, 557 in 15, 511 in 16, 491 in 17 and 479 and 477 in 18.")


if __name__ == "__main__":
    main()
