"""Verify the supply changes, offer coverage and the numbered play projection."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory


def main():
    sources = {"ch22_tree_floors": 7, "TreeView": 2, "Fold": 2,
               "Weave": 2, "Supply": 3, "Offers": 6, "Drawer": 4, "VisitCards": 4}
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="tree-supply-") as work:
        for name, count in sources.items():
            root = here.parents[3] / "monograph/checks" if name == "ch22_tree_floors" else here
            src = root / (name + ".v")
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *sources],
            cwd=work, check=True)
    print("Checked changes of supply, both choices and offer coverage for projected plays. No height-six numerical floors.")


if __name__ == "__main__":
    main()
