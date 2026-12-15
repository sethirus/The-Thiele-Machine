"""Rebuild all eight exact clock proofs from sources and recheck the kernel."""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

from make_bounds import CASES, generate

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--nine", action="store_true",
                        help="also check height five with nine slots (larger certificate)")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="tree-layers-") as directory:
        build_meter(directory)
        root = Path(directory)
        modules = []

        def compile_proof(source, expected):
            print("Checking", source.name, flush=True)
            if source.parent != root:
                copyfile(source, root / source.name)
            result = run(["coqc", "-q", "-noglob", source.name], cwd=root,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise RuntimeError(f"Unexpected assumptions in {source.name}\n{result.stdout}")
            modules.append(source.stem)

        compile_proof(BASE, 8)
        compile_proof(HERE / "Pocket.v", 2)
        compile_proof(HERE / "TreeView.v", 2)
        compile_proof(HERE / "Fold.v", 2)
        compile_proof(HERE / "Fast.v", 17)
        for height, cap, history in CASES:
            generate(root, height, cap, history)
            compile_proof(root / f"Lower{height}_{cap}.v", 1)
        compile_proof(HERE / "Small.v", 8)
        if args.nine:
            generate(root, 5, 9, 6)
            compile_proof(root / "Lower5_9.v", 1)
            compile_proof(HERE / "Nine.v", 1)
        print("Rechecking the generated labels, rules and paths", flush=True)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=root, check=True)
    print("Checked both clocks at heights 3 and 4 in the listed stocks and at height 5 in eight slots.")
    if args.nine:
        print("Also checked the 161-move visit and 339-move clean finish in nine slots.")


if __name__ == "__main__":
    main()
