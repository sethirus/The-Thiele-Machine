"""Check the fastest unmarked witnesses against the two clock floors."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    with TemporaryDirectory(prefix="tree-fast-") as directory:
        build_meter(directory)
        files = ((BASE, 8), (HERE / "Fast.v", 17))
        for path, count in files:
            copyfile(path, Path(directory) / path.name)
            result = run(["coqc", "-q", path.name], cwd=directory,
                         check=True, stdout=PIPE, text=True)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {path.name}\n{result.stdout}")
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *(p.stem for p, _ in files)],
            cwd=directory, check=True)
    print("Checked the two floors and fourteen matching plays at heights three through seven.")


if __name__ == "__main__":
    main()
