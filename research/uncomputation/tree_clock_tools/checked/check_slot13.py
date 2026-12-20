"""Rebuild the thirteen-place clean bound of slot_bound.cpp in the kernel.

SlotGen rebuilds the cards, arcs and clipped offers of ``6 13 5 --audit``
in Gallina. SlotCertify.certify checks every step with proved boolean
tests: each level join, every retained offer and its successors, the
cheapest prices for each pair of clipped words, and every compatible
pairing. Slot13 runs that test once by vm_compute when its proof is
closed and states the result for clean plays. Nothing is generated
outside Coq.

coqchk is not run by default. It would repeat the whole calculation;
pass --coqchk to run it as well."""
import argparse
import os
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
# Expected count of "Closed under the global context" per module.
FRAMEWORK = (
    ("ch22_tree_floors", 8), ("TreeView", 2), ("Fold", 2), ("Crossing", 1),
    ("Ranks", 5), ("Pairs", 3), ("Rounding", 6), ("SlotGen", 0),
    ("SlotJoin", 1), ("SlotOffers", 2), ("SlotPairs", 3), ("SlotCertify", 1),
)
FINAL = (("Thirteen", 5), ("Slot13", 1))
# A smaller major heap. The default Coq setting needs about twice the
# memory for the height-five card grid.
GC = "o=40"


def compile_module(work, name, reports, *, source=True, env=None):
    src = Path(work) / (name + ".v")
    if source:
        copyfile(FLOORS if name == FLOORS.stem else HERE / src.name, src)
    print("Checking", name, flush=True)
    out = run(["coqc", "-q", "-noglob", src.name], cwd=work, check=True,
              text=True, stdout=PIPE, env=env).stdout
    if out.splitlines() != ["Closed under the global context"] * reports:
        raise RuntimeError(f"Unexpected assumptions in {name}\n{out}")
    return name


def framework(work):
    """Compile the proved test and everything it rests on."""
    build_meter(str(work))
    return [compile_module(work, name, reports) for name, reports in FRAMEWORK]


def main(*, coqchk=False):
    env = dict(os.environ, OCAMLRUNPARAM=GC)
    with TemporaryDirectory(prefix="tree-slot13-") as directory:
        work = Path(directory)
        modules = framework(work)
        modules += [compile_module(work, name, reports, env=env) for name, reports in FINAL]
        if coqchk:
            print("Checking all modules and dependencies", flush=True)
            run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
                cwd=work, check=True, env=env)
    print("Height six, thirteen places: every clean play has at least 667 moves, "
          "and one has exactly 667.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coqchk", action="store_true",
                        help="also replay every module in coqchk (repeats the calculation)")
    main(coqchk=parser.parse_args().coqchk)
