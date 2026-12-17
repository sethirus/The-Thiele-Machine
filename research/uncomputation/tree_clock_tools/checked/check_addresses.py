"""Check the quoted board identifiers against the actual height-five grid."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from . import check_eleven_raises, large_sides, price_rows, twelve_slots
    from .check_supply import compile_modules
    from .check_ten import compile_module
    from .check_twelve import pieces
else:
    import check_eleven_raises, large_sides, price_rows, twelve_slots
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


def addresses(work, stock, names, prices=()):
    compile_module(work, f"Address{stock}", 3 if stock == 12 else 2)
    goal = "Address12"
    if stock == 11:
        goal = "Locations11"
        (work / "Locations11.v").write_text(proofs(names))
        compile_module(work, goal, 1, True)
    for name in prices:
        compile_module(work, name, 4, True)
    print("Rechecking", goal, "and dependencies", flush=True)
    run(["coqchk", "-silent", "-bytecode-compiler", "yes",
         goal, "RejectAddress", "CardDistances", "CardQuotes", "FinishCards", *prices],
        cwd=work, check=True)


def replay(work, rows, selected=(), dozen=()):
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
    addresses(work, stock, names, prices)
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
    args = cli.parse_args()
    with TemporaryDirectory(prefix="tree-addresses-") as directory:
        replay(Path(directory), args.eleven, args.price, args.price12)
