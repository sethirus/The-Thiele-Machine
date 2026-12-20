"""Prove the eleven-place first-visit bound by the full-supply route.

Every legal first visit to the root of the height-six tree with eleven
places takes at least 369 moves. Load11.minimum checks the splits.
PriceOrder.direct11_all reduces the 285 prices of full11.txt to 268. Each of
those is proved here, bound to its printed ticket, without any drawer check.

The corrections come from raised_full.cpp, the extractor with the search's
full-supply switch on. They are about sixty times larger than at twelve
places, so each table gets its own module, packed as in check_eleven_raises,
with its own location proof. A price module loads only its own table.

The run is resumable: a module whose compiled file sits beside an identical
source is not rebuilt. The final step rechecks the menu theorem and every
module it depends on with coqchk.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from . import check_eleven_raises, full_supply_rows, large_sides
    from .check_addresses import price_basis
    from .check_full_prices import BASE, EXTRA, built, ensure
    from .check_supply import compile_modules
    from .price_rows import tariff, walk
else:
    import check_eleven_raises, full_supply_rows, large_sides
    from check_addresses import price_basis
    from check_full_prices import BASE, EXTRA, built, ensure
    from check_supply import compile_modules
    from price_rows import tariff, walk

HERE = Path(__file__).resolve().parent
EXTRACTOR = HERE / "raised_full.cpp"
MENU = "full11.txt"
PRICES = 268
# Tables, raised boards and incoming moves of the full-supply corrections.
FIXED = (89, 1033413, 16705109)


def corrections(cards):
    """Extract the corrections for the full menu, one text per table."""
    with TemporaryDirectory(prefix="full-raises-") as tmp:
        binary = Path(tmp) / "raised_full"
        run(["c++", "-std=c++17", "-O3", "-I", str(HERE), str(EXTRACTOR), "-o", str(binary)],
            check=True)
        with open(cards, "rb") as stream:
            out = run([str(binary), "11", str(HERE / MENU)], stdin=stream,
                      stdout=PIPE, check=True, text=True).stdout
    lines = out.splitlines(keepends=True)
    tables, totals = {}, [0, 0, 0]
    for key, group in groupby(lines, lambda line: line.split()[1]):
        if key in tables:
            raise ValueError("Table split in the export: " + key)
        text, counts = check_eleven_raises.render(key, list(group))
        tables[key] = text
        totals = [x + y for x, y in zip(totals, counts[:3])]
    if tuple(totals) != FIXED:
        raise ValueError(f"Unexpected corrections {totals}")
    return tables


def location(key):
    """The address check for one correction table, kept beside it."""
    return f"""From Coq Require Import List.
Require Import Address11 LocalRaises BinaryRaises.
Require D{key}.
Lemma location : correct D{key}.task=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions location.
"""


def render(graph, key, corrected):
    """One price proof on the full-supply menu, as price_rows.render for the drawer route."""
    name = "D" + key
    price, limits = full_supply_rows.ticket(name, 11, MENU)
    plan = "[" + ";".join(map(str, limits)) + "]"
    if corrected:
        evidence = f"Require {name} Loc{key}."
        place = f"Loc{key}.location"
    else:
        evidence = f"""Module {name}.
Definition task : Bundle.row := ({plan},[],[]).
Example enough : Packed.fast task=true.
Proof. vm_compute. reflexivity. Qed.
Example located : Address11.correct task=true.
Proof. vm_compute. reflexivity. Qed.
End {name}."""
        place = f"{name}.located"
    return f"""From Coq Require Import List NArith.
Require Import Fold LocalRaises Sides11 Address11 CardDistances CardQuotes FinishCards.
Require Import IndexCards Raised CheckedPrices BinaryRaises.
Import ListNotations CardDistances.CardDistances.
{evidence}
Example same_plan : fst (fst {name}.task) = {plan}.
Proof. vm_compute. reflexivity. Qed.
{tariff(graph, 11, limits)}
Definition plan := Bundle.tests {name}.task.
Example graph_check : checks g5 {len(graph)+1}%positive tariff 11 plan=true.
Proof. vm_compute. reflexivity. Qed.
Definition graph_bound := sound _ _ _ _ _ graph_check.
Example claims : CardQuotes.covered g5 tariff (snd {name}.task)
 (obligations {name}.task)=true.
Proof. vm_compute. reflexivity. Qed.
Definition quoted := CardQuotes.certify _ _ _ _ claims.
Definition target := ({price},fst (fst {name}.task)).
Definition extra := LocalCosts.charge (Bundle.table {name}.task).
Example endpoints : Endpoints.ends 5 g5 code5 tariff extra target=true.
Proof. vm_compute. reflexivity. Qed.
Definition certificate rank := Endpoints.certify 5 11 g5 code5 tariff extra _ rank target
 named5 endpoints graph_bound
 (Address11.corrections {name}.task {name}.enough {place} _ _ _ quoted).
{walk(graph, 11)}"""


def menu(keys):
    """Assemble the 268 walk bounds into the theorem on numbered moves."""
    rows = []
    for key in keys:
        value, limits = full_supply_rows.ticket("D" + key, 11, MENU)
        rows.append(f"({value},[{';'.join(map(str, limits))}])")
    imports = "\n".join(f"Require PriceF11_{key}." for key in keys)
    steps = "\n".join(f" apply cons_paid;[exact PriceF11_{key}.walk_bound|]." for key in keys)
    return f"""From Coq Require Import List.
Require Import ch22_tree_floors TreeView Drawer VisitPairs VisitCut VisitBranch PriceOrder Load11.
{imports}
Import ListNotations.
Local Notation paid := (VisitBranch.lower 5 11 251).
Definition obligation (r:ticket) :=
 forall i z t xs, VisitCut.trip 11 (view 5 i empty) z t xs ->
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
Example same_direct : listed = MenuCut.direct11.
Proof. vm_compute. reflexivity. Qed.
Theorem all_rows : paid listed.
Proof.
 unfold listed.
{steps}
 exact nil_paid.
Qed.
Theorem first_visit11 : forall ms, legal 127 (heap_kids 127) 11 empty ms ->
 run empty ms 0=true -> 369<=length ms.
Proof.
 apply Load11.minimum. apply MenuCut.direct11_all.
 rewrite <- same_direct. exact all_rows.
Qed.
Print Assumptions first_visit11.
"""


def setup(work, cards, jobs):
    if not all((work / f"{name}.vo").exists() for name in BASE):
        compile_modules(work)
    for name, reports in EXTRA:
        ensure(work, name, reports, (HERE / f"{name}.v").read_text(encoding="utf-8"))
    with TemporaryDirectory(prefix="full-sides-", dir=work) as tmp:
        fresh = Path(tmp)
        graph = large_sides.sides(fresh, 11)
        names = [f"G{i}" for i in range(large_sides.PARTS[11])]
        texts = {name: (fresh / f"{name}.v").read_text(encoding="utf-8") for name in names}
        sides = (fresh / "Sides11.v").read_text(encoding="utf-8")
    stale = [name for name in names if not built(work, name, texts[name])]
    if stale or not built(work, "Sides11", sides):
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for job in [pool.submit(ensure, work, name, 0, texts[name]) for name in names]:
                job.result()
        (work / "Sides11.vo").unlink(missing_ok=True)
        (work / "Address11.vo").unlink(missing_ok=True)
    ensure(work, "Sides11", 3, sides)
    ensure(work, "Address11", 2, (HERE / "Address11.v").read_text(encoding="utf-8"))
    tables = corrections(cards)
    print(f"{len(tables)} correction tables", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for job in [pool.submit(ensure, work, f"D{key}", 1, text) for key, text in tables.items()]:
            job.result()
        for job in [pool.submit(ensure, work, f"Loc{key}", 1, location(key)) for key in tables]:
            job.result()
    return graph, set(tables)


def main(argv=None):
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path)
    cli.add_argument("cards", type=Path)
    cli.add_argument("--jobs", type=int, default=2)
    args = cli.parse_args(argv)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    keys = list(price_basis(11, full=True))
    if len(keys) != PRICES:
        raise ValueError("Expected the 268 undominated full-supply prices")
    graph, corrected = setup(work, args.cards, args.jobs)
    texts = {key: render(graph, key, key in corrected) for key in keys}
    del graph
    todo = [key for key in keys if not built(work, f"PriceF11_{key}", texts[key])]
    print(f"{len(keys) - len(todo)} of {len(keys)} prices already compiled", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = [pool.submit(ensure, work, f"PriceF11_{key}", 4, texts[key]) for key in todo]
        for done, job in enumerate(jobs, 1):
            job.result()
            print(f"price {done} of {len(todo)} compiled", flush=True)
    ensure(work, "MenuFull11", 1, menu(keys))
    print("Rechecking MenuFull11 and its dependencies", flush=True)
    run(["coqchk", "-silent", "-bytecode-compiler", "yes", "MenuFull11"], cwd=work, check=True)
    digest = sha256((work / "MenuFull11.v").read_bytes()).hexdigest()
    print(f"Proved 369<=length ms for every legal eleven-place first visit (MenuFull11.v {digest}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
