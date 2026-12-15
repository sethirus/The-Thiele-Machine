"""Build the paired tree certificates from sources and check their kernels."""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

from photographs import CASES, generate

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def check(stocks):
    with TemporaryDirectory(prefix="tree-photos-") as directory:
        build_meter(directory)
        work = Path(directory)
        modules = []

        def compile_proof(name, reports=1, generated=False):
            src = work / (name + ".v")
            if not generated:
                copyfile(FLOORS if name == FLOORS.stem else HERE / src.name, src)
            print("Checking", name, flush=True)
            out = run(["coqc", "-q", "-noglob", src.name], cwd=work, check=True,
                      text=True, stdout=PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * reports:
                raise RuntimeError(f"Unexpected assumptions in {name}\n{out}")
            modules.append(name)

        compile_proof(FLOORS.stem, 8)
        compile_proof("TreeView", 2)
        compile_proof("Fold", 2)
        compile_proof("Fast", 17)
        compile_proof("Crossing")
        compile_proof("Quick")
        compile_proof("Join")
        compile_proof("Five")
        for cap in stocks:
            generate(work, cap)
            compile_proof(f"Below{cap}", generated=True)
            compile_proof(f"Slips{cap}", reports=0, generated=True)
            compile_proof(f"FastCheck{cap}", generated=True)
            compile_proof(f"CheckMeet{cap}", generated=True)
            if cap == 10:
                compile_proof("Album")
                compile_proof("PhotoRates")
            compile_proof(f"Finish{cap}")
        print("Rechecking the generated modules and all dependencies", flush=True)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Checked stocks", *stocks, "and 13.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=int, choices=sorted(CASES),
                        help="check a single large certificate (by default check all three)")
    args = parser.parse_args()
    check(sorted(CASES) if args.stock is None else [args.stock])
