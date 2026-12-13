"""Propose two invariants from the compressed table. Coq checks them independently."""
import lzma
from pathlib import Path
import struct


TABLE = Path(__file__).resolve().parents[4] / "monograph/checks/certificates/stem_31.rows.xz"
# Top of the stem first, then down to the tree and across each triangle row.
BITS = (*range(51, 20, -1), *range(21))


def read_rows(path=TABLE):
    data = lzma.decompress(path.read_bytes())
    if len(data) % 9:
        raise ValueError("partial board")
    rows = list(struct.iter_unpack("<QB", data))
    if not rows or rows[0] != (0, 0):
        raise ValueError("missing start")
    last = -1
    for board, price in rows:
        if board <= last or board >> len(BITS) or board.bit_count() > 7 or price > 1:
            raise ValueError("invalid board or order")
        last = board
    return rows


def diagram(boards):
    """Share equal subtrees. Branches below seven occupied cells are irrelevant."""
    nodes = {}

    def visit(group, index=0, count=0):
        if not group:
            return 0
        if count == 7 or index == len(BITS):
            return 1
        mask = 1 << BITS[index]
        low, high = [], []
        for board in group:
            (high if board & mask else low).append(board)
        left = visit(low, index + 1, count)
        right = visit(high, index + 1, count + 1)
        if left == right:
            return left
        return nodes.setdefault((index, left, right), len(nodes) + 2)

    root = visit(boards)
    return nodes, root


def generate(output, table=TABLE):
    rows = read_rows(table)
    with output.open("w", encoding="ascii") as out:
        print("Require Import ch22_toll.\nImport TriangleFive.", file=out)
        for budget in (0, 1):
            nodes, root = diagram([b for b, price in rows if price <= budget])
            print(f"Definition inv{budget} :=", file=out)
            print("  let b0 := Leaf false in let b1 := Leaf true in", file=out)
            for (index, low, high), number in nodes.items():
                print(f"  let b{number} := Branch {index} b{low} b{high} in", file=out)
            print(f"  b{root}.", file=out)
