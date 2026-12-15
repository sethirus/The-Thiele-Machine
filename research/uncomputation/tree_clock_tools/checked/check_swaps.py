"""Recheck child swaps against the book's move rules. No distance data used."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[3] / "monograph/checks/ch22_toll.v"


def main():
    with TemporaryDirectory(prefix="tree-swaps-") as directory:
        files = ((HERE.parents[3] / "coq/kernel/nfi/UniversalCertificationCost.v", 1),
                 (BASE, 152), (HERE / "AnySwap.v", 2))
        for path, count in files:
            copyfile(path, Path(directory) / path.name)
            result = run(["coqc", "-q", path.name], cwd=directory,
                         check=True, stdout=PIPE, text=True)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {path.name}\n{result.stdout}")
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *(p.stem for p, _ in files)],
            cwd=directory, check=True)
    print("Child swaps preserve both finish conditions at equal time, room and marks.")


if __name__ == "__main__":
    main()
