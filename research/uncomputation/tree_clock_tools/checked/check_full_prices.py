"""Prove the twelve-place first-visit floor of 344 by the full-supply route.

VisitBranch.FullSupply.direct needs no drawer: give both branches the whole
stock, split wherever two allowances conflict, and price every branch walk.
Load12.minimum checks the splits. PriceOrder.direct12_all reduces the 751
prices of full12.txt to 603. This script proves each of those 603 prices
against the height-five graph, with the corrections that raised_rows.cpp
extracts for the full menu, and assembles them into one theorem on
numbered moves:

    forall ms, legal 127 (heap_kids 127) 12 empty ms ->
      run empty ms 0=true -> 344 <= length ms

The run takes about a day. It keeps its work in the directory given and
skips a module whose source is unchanged and already compiled, so it can be
restarted. Nothing is trusted from a skipped compile: the last step rechecks
the final theorem and every module it depends on with coqchk.

    python3 checked/check_full_prices.py WORK CARDS [--jobs 2]

CARDS is the twelve-place card stream written by visit_search.write_cards.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from . import twelve_slots
    from .check_addresses import price_basis
    from .check_supply import compile_modules
    from .check_ten import compile_module
    from . import full_supply_rows
    from .local_raises import parse
else:
    import twelve_slots
    from check_addresses import price_basis
    from check_supply import compile_modules
    from check_ten import compile_module
    import full_supply_rows
    from local_raises import parse

HERE = Path(__file__).resolve().parent
EXTRACTOR = HERE / "raised_rows.cpp"
# Every module compile_modules builds, with the extra ones the price proofs need.
BASE = ["ch22_tree_floors", "TreeView", "Fold", "Weave", "Supply", "Offers", "Drawer", "VisitCards",
        "Distances", "BoardSwap", "VisitPairs", "Replay11", "Replay12", "VisitCut", "VisitBranch",
        "Load11", "Load12", "CheckedPrices", "Raised", "GridCode", "IndexCards", "SmallGrid",
        "SwapCode", "LocalRaises", "Cert12", "IndexedRaises", "BinaryRaises"]
EXTRA = [("PriceOrder", 5), ("Address", 1), ("RejectAddress", 1), ("CardDistances", 3),
         ("CardQuotes", 2), ("FinishCards", 3)]
FIXED = {"tables": 124, "rows": 17041, "moves": 337180}


def built(work, name, text):
    """A module counts as built when its .vo exists beside exactly this source."""
    v, vo = work / f"{name}.v", work / f"{name}.vo"
    return v.exists() and vo.exists() and v.read_text(encoding="utf-8") == text


def ensure(work, name, reports, text):
    if built(work, name, text):
        return name
    (work / f"{name}.v").write_text(text, encoding="utf-8")
    return compile_module(work, name, reports, True)


def corrections(cards):
    """Extract the corrections for the full menu and check their totals."""
    with TemporaryDirectory(prefix="full-raises-") as tmp:
        binary = Path(tmp) / "raised_rows"
        run(["c++", "-std=c++17", "-O3", str(EXTRACTOR), "-o", str(binary)], check=True)
        with open(cards, "rb") as stream:
            out = run([str(binary), "12", str(HERE / "full12.txt")], stdin=stream,
                      stdout=PIPE, check=True, text=True).stdout
    lifts, _ = parse(out)
    return out, lifts


def setup(work, cards):
    if not all((work / f"{name}.vo").exists() for name in BASE):
        compile_modules(work)
    for name, reports in EXTRA:
        ensure(work, name, reports, (HERE / f"{name}.v").read_text(encoding="utf-8"))
    # Regenerate the graph beside the work and keep compiled pieces that match.
    with TemporaryDirectory(prefix="full-sides-", dir=work) as tmp:
        fresh = Path(tmp)
        graph = twelve_slots.sides(fresh)
        names = [f"G{i}" for i in range(twelve_slots.GRID_MODULES)]
        texts = {name: (fresh / f"{name}.v").read_text(encoding="utf-8") for name in names}
        sides = (fresh / "Sides12.v").read_text(encoding="utf-8")
    stale = [name for name in names if not built(work, name, texts[name])]
    if stale or not built(work, "Sides12", sides):
        # A changed piece invalidates everything compiled against it.
        with ThreadPoolExecutor(max_workers=2) as pool:
            for job in [pool.submit(ensure, work, name, 0, texts[name]) for name in names]:
                job.result()
        (work / "Sides12.vo").unlink(missing_ok=True)
        (work / "Address12.vo").unlink(missing_ok=True)
    ensure(work, "Sides12", 3, sides)
    ensure(work, "Address12", 3, (HERE / "Address12.v").read_text(encoding="utf-8"))
    raises, lifts = corrections(cards)
    cert, total = full_supply_rows.full_source(raises)
    if total[:3] != (FIXED["tables"], FIXED["rows"], FIXED["moves"]):
        raise ValueError(f"Unexpected corrections {total}")
    ensure(work, "CertFull12", 1, cert)
    return graph, lifts


def menu(keys):
    """Assemble the 603 walk bounds into the theorem on numbered moves."""
    rows = []
    for key in keys:
        value, limits = full_supply_rows.ticket("D" + key)
        rows.append(f"({value},[{';'.join(map(str, limits))}])")
    imports = "\n".join(f"Require Price12_{key}." for key in keys)
    steps = "\n".join(f" apply cons_paid;[exact Price12_{key}.walk_bound|]." for key in keys)
    return f"""From Coq Require Import List.
Require Import ch22_tree_floors TreeView Drawer VisitPairs VisitCut VisitBranch PriceOrder Load12.
{imports}
Import ListNotations.
Local Notation paid := (VisitBranch.lower 5 12 227).
Definition obligation (r:ticket) :=
 forall i z t xs, VisitCut.trip 12 (view 5 i empty) z t xs ->
 top z=true -> length (snd r)=load z -> obey xs (snd r) -> fst r<=t.
Lemma cons_paid (r:ticket) rest : obligation r -> paid rest -> paid (r::rest).
Proof.
 intros H A i z t xs T U L C k p [E|I] D O.
 - subst r. exact (H i z t xs T U D O).
 - exact (A i z t xs T U L C k p I D O).
Qed.
Lemma nil_paid : paid [].
Proof. intros i z t xs T U L C k p I. inversion I. Qed.
Definition listed : list ticket := [{';'.join(rows)}].
Example same_direct : listed = MenuCut.direct12.
Proof. vm_compute. reflexivity. Qed.
Theorem all_rows : paid listed.
Proof.
 unfold listed.
{steps}
 exact nil_paid.
Qed.
Theorem first_visit12 : forall ms, legal 127 (heap_kids 127) 12 empty ms ->
 run empty ms 0=true -> 344<=length ms.
Proof.
 apply Load12.minimum. apply MenuCut.direct12_all.
 rewrite <- same_direct. exact all_rows.
Qed.
Print Assumptions first_visit12.
"""


def main(argv=None):
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    cli.add_argument("cards", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    args = cli.parse_args(argv)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    keys = list(price_basis(12, full=True))
    if len(keys) != 603:
        raise ValueError("Expected the 603 undominated full-supply prices")
    graph, lifts = setup(work, args.cards)
    texts = {key: full_supply_rows.render_twelve(graph, "D" + key, lifts) for key in keys}
    del graph
    todo = [key for key in keys if not built(work, f"Price12_{key}", texts[key])]
    print(f"{len(keys) - len(todo)} of {len(keys)} prices already compiled", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = [pool.submit(ensure, work, f"Price12_{key}", 4, texts[key]) for key in todo]
        for done, job in enumerate(jobs, 1):
            job.result()
            print(f"price {done} of {len(todo)} compiled", flush=True)
    ensure(work, "MenuFull12", 1, menu(keys))
    print("Rechecking MenuFull12 and its dependencies", flush=True)
    run(["coqchk", "-silent", "-bytecode-compiler", "yes", "MenuFull12"], cwd=work, check=True)
    digest = sha256((work / "MenuFull12.v").read_bytes()).hexdigest()
    print(f"Proved 344<=length ms for every legal twelve-place first visit (MenuFull12.v {digest}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
