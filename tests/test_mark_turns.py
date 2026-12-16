"""Independently read the numbered Coq plays and the raw child distances."""
from pathlib import Path
import re
from math import inf

import pytest

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def price(stock, cap, marks):
    text = (HERE / f"out4/h4_S{stock}.txt").read_text()
    row, = re.findall(rf"^  reachk e={marks}: (.*)$", text, re.M)
    cells = row.split()
    assert len(cells) == stock and 1 <= cap <= stock
    v = cells[cap - 1]
    return inf if v == "-" else int(v)


def can_share(x, y):
    # Direct interleaving search, independent of the suffix theorem.
    seen = set()
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            if a + b <= 10 and ((i, j) == (0, 0) or
                               (i - 1, j) in seen or (i, j - 1) in seen):
                seen.add((i, j))
    return (len(x) - 1, len(y) - 1) in seen


@pytest.mark.parametrize("budget,left,right,paid", [
    (1, 68, 58, [(61, 10)]),
    (2, 58, 58, [(22, 8), (51, 10)]),
    (3, 58, 56, [(22, 8), (51, 10), (94, 28)]),
])
def test_wait_to_place_the_child(budget, left, right, paid):
    body, = re.findall(rf"moves{budget} : list nat := \[(.*?)\]",
                       (HERE / "Visit10.v").read_text(), re.S)
    moves = list(map(int, body.split(";")))
    assert moves[-2:] == [2, 1] and len(moves) == left + right + 2
    board, charges = set(), []
    x, y = [0], [0]
    for tick, v in enumerate(moves, 1):
        assert 1 <= v <= 63
        if v < 32 and not {2*v, 2*v+1} <= board:
            assert v in board
            charges.append((tick, v))
        board ^= {v}
        assert len(board) <= 10
        if tick == left:
            assert board == {4, 5}
        if tick < len(moves):
            side = v >> (v.bit_length() - 2)
            assert side == (3 if left < tick <= left + right else 2)
            if side == 2:
                x.append(len(board) - y[-1])
            else:
                y.append(len(board) - x[-1])
    assert charges == paid
    assert board == {1, 2, 3, 4, 5, 12, 13, 14, 15, 30}
    assert can_share(x, y)
    assert x[-1] + max(y) == 11 and y[-1] + max(x) == 16

    # The second height-four tree needs at least six free places.
    costs = [price(10, j, a) + price(10-j, 9-j, budget-a) + 1
             for j in range(1, 5) for a in range(budget + 1)]
    assert min(costs) == len(moves) + 2
    raw = (HERE / "out4/h5_S10.txt").read_text()
    assert re.findall(rf"^e={budget} reach=(\d+) ", raw, re.M) == [str(len(moves))]
