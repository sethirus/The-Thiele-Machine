"""Verify the supply changes, offer coverage and the numbered play projection."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
    from .grid_code import example
    from .local_raises import source as sparse_source
    from .visit_tables import CASES, direct_source, source
else:
    from certification import build_meter
    from grid_code import example
    from local_raises import source as sparse_source
    from visit_tables import CASES, direct_source, source


def compile_modules(work, *, price_inputs_only=False):
    sources = {"ch22_tree_floors": 8, "TreeView": 2, "Fold": 2,
               "Weave": 3, "Supply": 3, "Offers": 6, "Drawer": 4, "VisitCards": 4,
               "Distances": 7, "BoardSwap": 4, "VisitPairs": 4,
               **{f"Replay{stock}": 1 for stock in CASES}, "VisitCut": 4,
               "VisitBranch": 5, **{f"Load{stock}": 1 for stock in CASES}}
    if not price_inputs_only:
        sources.update({"CheckedPrices": 3, "Raised": 4, "GridCode": 1, "IndexCards": 1,
                        "SmallGrid": 3, "SwapCode": 3, "LocalRaises": 5, "Cert12": 5,
                        "IndexedRaises": 1, "BinaryRaises": 1})
    here = Path(__file__).resolve().parent
    build_meter(work)
    for name, count in sources.items():
        root = here.parents[3] / "monograph/checks" if name == "ch22_tree_floors" else here
        src = root / (name + ".v")
        target = Path(work) / src.name
        if name.startswith("Replay"):
            target.write_text(source(int(name[6:])))
        elif name.startswith("Load"):
            target.write_text(direct_source(int(name[4:])))
        elif name == "Cert12":
            target.write_text(sparse_source())
        elif name == "SmallGrid":
            target.write_text(example())
        else:
            copyfile(src, target)
        result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                     check=True, text=True, stdout=PIPE)
        if result.stdout.splitlines() != ["Closed under the global context"] * count:
            raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
    return sources


def main():
    with TemporaryDirectory(prefix="tree-supply-") as work:
        sources = compile_modules(work)
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *sources],
            cwd=work, check=True)
    print("Checked supply changes, projection, price rules, board corrections, both pair tables and conditional first-visit bounds.\nThe full-supply route needs no drawers but still requires the individual price proofs.\nThe 184 corrections for twelve places use 3106 projected price bounds. Their addresses and values, the drawer checks and finish coverage remain open. Check eleven-place corrections separately with check_eleven_raises.py.")


if __name__ == "__main__":
    main()
