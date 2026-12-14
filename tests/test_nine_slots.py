"""Cross-check the four price classes and the numbered 531-move route."""
from pathlib import Path
import re

import pytest

from research.uncomputation.tree_clock_tools.checked import nine_slots as nine

HERE = Path(nine.__file__).parent
ROOT = HERE.parents[3]
TEXT = (ROOT / 'monograph/tree_nine.tex').read_text()


def test_visit_and_lift():
    s = (HERE / 'Visit.v').read_text()
    moves = list(map(int, re.search(r'reach6_9 : list nat := \[([^]]+)\]', s)[1].split(';')))
    assert len(moves) == 531
    board = set()
    for i, v in enumerate(moves, 1):
        assert 0 <= v < 127
        assert v >= 63 or {2*v+1, 2*v+2} <= board
        board ^= {v}
        assert len(board) <= 9
        if i == 339:
            assert board == {1}
        if i == 529:
            # Remove the leading right turn in each local heap address.
            bits = [bin(u+1)[3:] for u in board if u != 1]
            assert all(x[0] == '1' for x in bits)
            right = sorted(int('1'+x[1:], 2)-1 for x in bits)
            assert ','.join(map(str, right)) == '0,1,2,5,6,13,14,29'
            assert ','.join(map(str, right)) in TEXT
    assert moves[-2:] == [6, 0]
    assert 0 in board and len(board) == 9
    assert '339+190+1+1=531' in TEXT


def test_discount():
    assert nine.update((9, 8, 7), 4) == (9, 8, 4, 4)
    assert nine.update((9, 8, 7), 2) == (9, 8)
    assert nine.update((9, 8), 1) == (9,)
    assert nine.update((), 1) == (1,)
    assert nine.update((9,), 0) == ()


@pytest.mark.slow
def test_four_prices(tmp_path):
    graph, lines = nine.sides(tmp_path)
    paths = nine.branch(graph)
    assert lines == 730814 and '730,814' in TEXT
    cards, slips, least, rates = nine.tally(graph, paths)
    assert (cards, slips, least) == (16187, 71035, 8)
    assert f'{cards:,}' in TEXT and f'{slips:,}' in TEXT
    assert rates == (165, 191, 339, 429)
    assert '&'.join(map(str, rates)) in TEXT
    assert min(rates[0]+rates[3], rates[1]+rates[2])+1 == 531
