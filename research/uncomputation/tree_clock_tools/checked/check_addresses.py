"""Check the quoted board identifiers against the actual height-five grid."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from . import check_eleven_raises, large_sides, price_rows, twelve_slots
    from .visit_tables import CASES
    from .check_supply import compile_modules
    from .check_ten import compile_module
    from .check_twelve import pieces
else:
    import check_eleven_raises, large_sides, price_rows, twelve_slots
    from visit_tables import CASES
    from check_supply import compile_modules
    from check_ten import compile_module
    from check_twelve import pieces


def proofs(names):
    if len(set(names)) != 66 or len(names) != 66:
        raise ValueError("Need 66 distinct correction lists")
    lines = ["From Coq Require Import List.",
             "Require Import Address11 LocalRaises BinaryRaises.",
             "Import ListNotations.",
             "Require " + " ".join(names) + "."]
    for name in names:
        lines.extend([
            f"Lemma location{name} : correct {name}.task=true.",
            "Proof. vm_compute. reflexivity. Qed.",
        ])
    rows = ";".join(name + ".task" for name in names)
    lines.extend([
        f"Definition schedules : list Bundle.row := [{rows}].",
        r"Theorem all_checked : Forall (fun r=>Packed.fast r=true /\ correct r=true) schedules.",
        "Proof. unfold schedules.",
    ])
    for name in names:
        lines.append(f" constructor; [exact (conj {name}.enough location{name})|].")
    lines.extend([" constructor. Qed.", "Print Assumptions all_checked."])
    return "\n".join(lines) + "\n"


def price_basis(stock, full=False):
    """Discard a request only when another of equal load covers it."""
    if stock not in CASES:
        raise ValueError("Unknown stock")
    stem = "full" if full else "visit"
    expected = {11: 285, 12: 751}[stock] if full else CASES[stock][2]
    rows = {}
    for line in Path(__file__).with_name(f"{stem}{stock}.txt").read_text().splitlines():
        if line.startswith("price "):
            _, time, key = line.split()
            rows[key] = (int(time), tuple(int(c, 16) for c in reversed(key)))
    if len(rows) != expected:
        raise ValueError("Missing or repeated price rows")
    return {key: (time, p) for key, (time, p) in rows.items()
            if not any(other != key and len(q) == len(p) and cost >= time
                       and all(x <= y for x, y in zip(p, q))
                       for other, (cost, q) in rows.items())}


def aggregate(stock, modules, *, ordered=False):
    """Reduce the exact VisitBranch premise to the unproved rows in menu order."""
    if stock not in (11, 12):
        raise ValueError("Expected eleven or twelve places")
    prefix = "Price" if stock == 11 else "Price12_"
    menu = Path(__file__).with_name(f"visit{stock}.txt").read_text().splitlines()
    keys = [line.split()[2] for line in menu if line.startswith("price ")]
    if len(keys) != CASES[stock][2]:
        raise ValueError("Missing price rows")
    if ordered:
        keys = list(price_basis(stock))
    wanted = set(modules)
    if ((not wanted and not ordered) or len(modules) != len(wanted) or len(keys) != len(set(keys))
            or not wanted <= {prefix + key for key in keys}):
        raise ValueError("Expected distinct modules from this stock's price menu")
    cap = 251 if stock == 11 else 227
    steps, missing = [], []
    imports = ["Require " + " ".join(sorted(wanted)) + "."] if wanted else []
    if ordered:
        imports.append("Require Import PriceOrder.")
        steps.append(f" refine (fun H => MenuCut.short{stock}_all "
                     f"((_:paid remaining -> paid MenuCut.short{stock}) H)).")
    for key in keys:
        module = prefix + key
        if module in wanted:
            steps.append(f" apply discharge. exact {module}.walk_bound.")
        else:
            value, limits = price_rows.ticket("D" + key, stock)
            missing.append(f"({value},[{';'.join(map(str, limits))}])")
            steps.append(" apply retain.")
    complete = "" if missing else f"""Theorem all_rows : paid Replay{stock}.prices.
Proof. apply reduce. intros i z t xs T U L C k p I. inversion I. Qed.
Print Assumptions all_rows.
"""
    return f"""From Coq Require Import List.
Require Import ch22_tree_floors TreeView Drawer VisitPairs VisitCut VisitBranch.
{chr(10).join(imports)}
Import ListNotations.
Local Notation paid := (VisitBranch.lower 5 {stock} {cap}).
Definition obligation (r:ticket) :=
 forall i z t xs, VisitCut.trip {stock} (view 5 i empty) z t xs ->
 top z=true -> length (snd r)=load z -> obey xs (snd r) -> fst r<=t.
Lemma discharge (r:ticket) a b :
 obligation r -> (paid a -> paid b) -> paid a -> paid (r::b).
Proof.
 intros H K A i z t xs T U L C k p [E|I] D O.
 - subst r. exact (H i z t xs T U D O).
 - exact (K A i z t xs T U L C k p I D O).
Qed.
Lemma retain (r:ticket) a b :
 (paid a -> paid b) -> paid (r::a) -> paid (r::b).
Proof.
 intros K A i z t xs T U L C k p [E|I] D O.
 - exact (A i z t xs T U L C k p (or_introl E) D O).
 - refine (K _ i z t xs T U L C k p I D O).
   intros j w u ys V W X Y l q J. exact (A j w u ys V W X Y l q (or_intror J)).
Qed.
Definition remaining : list ticket := [{';'.join(missing)}].
Theorem reduce : paid remaining -> paid Replay{stock}.prices.
Proof.
{chr(10).join(steps)}
 exact (fun h=>h).
Qed.
{complete}Print Assumptions reduce.
"""


def verify_order(work):
    compile_modules(work, price_inputs_only=True)
    compile_module(work, "PriceOrder", 5)
    for stock in CASES:
        code = aggregate(stock, [], ordered=True)
        direct = ";".join(f"({t},[{';'.join(map(str, p))}])"
                          for t, p in price_basis(stock, full=True).values())
        code += f"""Example same_visit : remaining = MenuCut.short{stock}.
Proof. reflexivity. Qed.
Example same_direct : [{direct}] = MenuCut.direct{stock}.
Proof. reflexivity. Qed.
"""
        name = f"Basis{stock}"
        (work / (name + ".v")).write_text(code)
        compile_module(work, name, 1, True)
    run(["coqchk", "-silent", "-bytecode-compiler", "yes", "PriceOrder",
         "Basis11", "Basis12"], cwd=work, check=True)
    print("Checked same-load price reductions for both routes at 11 and 12 places.")


def addresses(work, stock, names, prices=(), *, ordered=False):
    compile_module(work, f"Address{stock}", 3 if stock == 12 else 2)
    goal = "Address12"
    if stock == 11:
        goal = "Locations11"
        (work / "Locations11.v").write_text(proofs(names))
        compile_module(work, goal, 1, True)
    for name in prices:
        compile_module(work, name, 4, True)
    if prices:
        menu = f"Menu{stock}"
        code = aggregate(stock, prices, ordered=ordered)
        (work / (menu + ".v")).write_text(code)
        compile_module(work, menu, 2 if "Theorem all_rows" in code else 1, True)
        prices = [*prices, menu]
    print("Rechecking", goal, "and dependencies", flush=True)
    run(["coqchk", "-silent", "-bytecode-compiler", "yes",
         goal, "RejectAddress", "CardDistances", "CardQuotes", "FinishCards", *prices],
        cwd=work, check=True)


def replay(work, rows, selected=(), dozen=(), *, ordered=False):
    if selected and rows is None:
        raise ValueError("Select a price schedule from the eleven-place export")
    if dozen and rows is not None:
        raise ValueError("Select a twelve-place schedule without --eleven")
    if len(selected) != len(set(selected)) or len(dozen) != len(set(dozen)):
        raise ValueError("Repeated price schedule")
    for name in selected:
        price_rows.ticket(name, 11)
    for name in dozen:
        price_rows.ticket(name, 12)
    prices = []
    compile_modules(work)
    if ordered:
        compile_module(work, "PriceOrder", 5)
    compile_module(work, "Address", 1)
    compile_module(work, "RejectAddress", 1)
    compile_module(work, "CardDistances", 3)
    compile_module(work, "CardQuotes", 2)
    compile_module(work, "FinishCards", 3)
    if rows is None:
        stock = 12
        names = []
        graph = twelve_slots.sides(work)
        for name in dozen:
            goal = "Price12_" + name[1:]
            (work / (goal + ".v")).write_text(price_rows.render_twelve(graph, name))
            prices.append(goal)
        del graph
        count = twelve_slots.GRID_MODULES
    else:
        stock = 11
        names = check_eleven_raises.generate(rows, work)
        for name in names:
            compile_module(work, name, 1, True)
        graph = large_sides.sides(work, stock)
        for name in selected:
            goal = "Price" + name[1:]
            (work / (goal + ".v")).write_text(price_rows.render(graph, name, plain=name not in names))
            prices.append(goal)
        del graph
        count = large_sides.PARTS[stock]
    pieces(work, "G", count)
    compile_module(work, f"Sides{stock}", 3, True)
    addresses(work, stock, names, prices, ordered=ordered)
    print(f"Checked {stock}-place addresses and child exchanges, "
          f"including {len(prices)} price schedules. The full visit bound needs the complete menu and drawers.")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--eleven", type=Path, metavar="ROWS",
                     help="Use the eleven-place export instead of the twelve-place data.")
    cli.add_argument("--price", action="append", default=[], metavar="SCHEDULE",
                     help="Also check a graph price column group, e.g. D999, with --eleven.")
    cli.add_argument("--price12", action="append", default=[], metavar="SCHEDULE",
                     help="Also prove a twelve-place walk bound, e.g. D69aaa. Repeat to check more.")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--check-order", action="store_true",
                      help="Prove both menu reductions, without assuming any price proved.")
    mode.add_argument("--ordered-prices", action="store_true",
                      help="Prove every undominated price and derive the original joint bound.")
    mode.add_argument("--all-prices", action="store_true",
                     help="Prove every row in the selected price menu and their joint bound.")
    args = cli.parse_args()
    if args.check_order:
        if args.price or args.price12 or args.eleven is not None:
            cli.error("Use --check-order alone")
        with TemporaryDirectory(prefix="tree-order-") as directory:
            verify_order(Path(directory))
        raise SystemExit(0)
    if args.all_prices or args.ordered_prices:
        if args.price or args.price12:
            cli.error("Use the complete menu alone or with --eleven ROWS")
        stock = 11 if args.eleven is not None else 12
        selected = args.price if stock == 11 else args.price12
        if args.ordered_prices:
            selected.extend("D" + key for key in price_basis(stock))
        else:
            selected.extend("D" + line.split()[2] for line in
                            Path(__file__).with_name(f"visit{stock}.txt").read_text().splitlines()
                            if line.startswith("price "))
    with TemporaryDirectory(prefix="tree-addresses-") as directory:
        replay(Path(directory), args.eleven, args.price, args.price12,
               ordered=args.ordered_prices)
