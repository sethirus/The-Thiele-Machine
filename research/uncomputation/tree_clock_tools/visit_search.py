"""Explore lower prices for first visits. No result here replaces the Coq gate."""
import argparse
from pathlib import Path
from struct import Struct
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .checked.visit_tables import check_output
    from .checked.make_bounds import combine, leaf_cards
    from .checked.twelve_slots import extra_columns
else:
    from checked.visit_tables import check_output
    from checked.make_bounds import combine, leaf_cards
    from checked.twelve_slots import extra_columns


def write_cards(out, stock):
    """Only the card identifiers matter, not the names of the colours."""
    word = Struct("=I").pack
    entry = Struct("=IIII").pack
    graph = leaf_cards()
    for h in range(1, 6):
        if stock == 12 and h >= 4:
            graph, pairs = extra_columns(graph, h)
        else:
            graph, pairs, _ = combine(graph, stock, stock - (3 if h < 5 else 6))
        print(f"Height {h}, {len(pairs)} lines, {len(graph)} cards", flush=True)
        out.write(word(len(pairs)))
        for (bit, left, right), card in pairs.items():
            out.write(entry(bit, left, right, card))
        del pairs
    out.write(word(len(graph)))
    for i, (load, bit, edges) in graph.items():
        out.write(entry(i, load, bit, len(edges)))
        for j in edges:
            out.write(word(j))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=int, choices=(11, 12))
    p.add_argument("--full-supply", action="store_true",
                   help="Start both branches at full supply and check all final counts.")
    args = p.parse_args()
    with TemporaryDirectory(prefix="first-visit-") as folder:
        binary = Path(folder) / "search"
        source = Path(__file__).with_suffix(".cpp")
        run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
             source, "-o", binary], check=True)
        with (Path(folder) / "cards").open("w+b") as out:
            write_cards(out, args.stock)
            out.seek(0)
            mode = "--full-supply" if args.full_supply else "--tables"
            result = run([binary, str(args.stock), mode], stdin=out,
                         stdout=PIPE, check=True, text=True)
            check_output(args.stock, result.stdout, args.full_supply)
            for line in result.stdout.splitlines():
                if not line.startswith(("offer ", "price ")):
                    print(line)


if __name__ == "__main__":
    main()
