"""Propose invariants from the compressed table. Coq checks them independently."""
import lzma
from pathlib import Path
import struct


TABLE = Path(__file__).resolve().parents[4] / "monograph/checks/certificates/stem_31.rows.xz"
LONG_TABLE = TABLE.with_name("stem_47.rows.xz")
# Top of the stem first, then down to the tree and across each triangle row.
BITS = (*range(51, 20, -1), *range(21))


LONG_BITS = (*range(61, 14, -1), *range(15))


def read_rows(path=TABLE, *, bits=BITS, budget=1):
    data = lzma.decompress(path.read_bytes())
    if len(data) % 9:
        raise ValueError("partial board")
    rows = list(struct.iter_unpack("<QB", data))
    if not rows or rows[0] != (0, 0):
        raise ValueError("missing start")
    last = -1
    for board, price in rows:
        if board <= last or board >> len(bits) or board.bit_count() > 7 or price > budget:
            raise ValueError("invalid board or order")
        last = board
    return rows


def diagram(boards, bits=BITS, *, dense=False):
    """Share equal subtrees. Branches below seven occupied cells are irrelevant."""
    nodes = {}

    def visit(group, index=0, count=0):
        if not group:
            return 0
        if count == 7 or index == len(bits):
            return 1
        mask = 1 << bits[index]
        low, high = [], []
        for board in group:
            (high if board & mask else low).append(board)
        left = visit(low, index + 1, count)
        right = visit(high, index + 1, count + 1)
        if left == right and not dense:
            return left
        return nodes.setdefault((index, left, right), len(nodes) + 2)

    root = visit(boards)
    return nodes, root


def emit_layer(out, nodes, root, budget):
    # Children precede parents. Propagate the smallest possible number of
    # pennies already used along any incoming path. Shared.v checks each
    # parent-to-child inequality, including the root at zero.
    used = {root: 0}
    for (_, low, high), parent in reversed(nodes.items()):
        for child, extra in ((low, 0), (high, 1)):
            used[child] = min(used.get(child, 8), used[parent] + extra)
    print(f"Definition layer{budget} := let b0 := terminal false in let b1 := terminal true in", file=out)
    for (index, low, high), number in nodes.items():
        print(f"  let b{number} := join {index} {used[number]} b{low} b{high} in", file=out)
    print(f"  b{root}.", file=out)
    print(f"Definition two{budget} := value layer{budget}.", file=out)


def generate(output, table=TABLE, *, long=False):
    bits, maximum, prefix = (LONG_BITS, 2, "two") if long else (BITS, 1, "inv")
    rows = read_rows(table, bits=bits, budget=maximum)
    with output.open("w", encoding="ascii") as out:
        print("Require Import ch22_toll.\nImport TriangleFive.", file=out)
        if long:
            print("Require Import Shared.", file=out)
        for budget in range(maximum + 1):
            nodes, root = diagram([b for b, price in rows if price <= budget], bits, dense=long)
            if long:
                emit_layer(out, nodes, root, budget)
                continue
            print(f"Definition {prefix}{budget} :=", file=out)
            print("  let b0 := Leaf false in let b1 := Leaf true in", file=out)
            for (index, low, high), number in nodes.items():
                print(f"  let b{number} := Branch {index} b{low} b{high} in", file=out)
            print(f"  b{root}.", file=out)
