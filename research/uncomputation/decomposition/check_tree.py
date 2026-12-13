"""Rebuild the tree bounds and check the proof objects in an empty directory."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

from stem.diagram import generate


HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "monograph/checks/ch22_toll.v"


def main():
    with TemporaryDirectory(prefix="tree-proof-") as directory:
        root = Path(directory)
        generate(root / "Upper.v")
        files = [
            (BASE, 151), (HERE / "TreeHome.v", 6), (HERE / "TreePrices.v", 2),
            (HERE / "stem/StemBoard.v", 0), (root / "Upper.v", 0),
            (HERE / "stem/Checks.v", 0), (HERE / "stem/Projection.v", 0),
            (HERE / "stem/StemProof.v", 2),
            (HERE / "stem/Cut.v", 1), (HERE / "stem/Track.v", 1),
            (HERE / "stem/Bridge.v", 2), (HERE / "stem/Layout.v", 0),
            (HERE / "stem/FirstJump.v", 4),
            (HERE / "stem/Residue.v", 1), (HERE / "stem/Retained.v", 3),
        ]
        for source, count in files:
            if source.parent != root:
                copyfile(source, root / source.name)
            print("Compiling", source.name, flush=True)
            proof = run(["coqc", "-q", source.name], cwd=root, text=True,
                        stdout=-1, check=True)
            if proof.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"{source.name} unexpected assumptions report\n{proof.stdout}")
        print("Rechecking all modules", flush=True)
        run(["coqchk", "-silent", *(f.stem for f, _ in files)], cwd=root, check=True)
        print("Tree constructions, height-36 jump and remaining price reduction checked.")


if __name__ == "__main__":
    main()
