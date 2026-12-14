"""Recompute the printed ten-place case split independently of Coq's checker."""
from pathlib import Path
import re

import pytest

from research.uncomputation.tree_clock_tools.checked import large_sides as sides

ROOT = Path(__file__).resolve().parents[1]
TEXT = (ROOT / 'monograph/tree_ten.tex').read_text()
PROOF = (Path(sides.__file__).parent / 'Bills10.v').read_text()


def test_highs():
    assert sides.update_three((10, 9, 8, 7, 6), 4) == (10, 9, 8, 4)
    assert sides.update_three((10, 9, 8, 7), 2) == (10, 9)
    assert sides.update_three((10, 9), 3) == (10, 9, 3)
    assert sides.update_three((10,), 0) == ()
    assert sides.update_three((), 1) == (1,)


def test_bills_on_page():
    for name in ('monograph.tex', 'thiele_machine_math_spec.tex'):
        src = (ROOT / 'monograph' / name).read_text()
        assert src.count(r'\input{tree_ten.tex}') == 1
        assert src.index('tree_routes.tex') < src.index('tree_ten.tex')
    paper = (ROOT / 'research/papers/room_time_erasure.tex').read_text()
    for text in (TEXT, paper):
        for expected, sums in (
            (401, [(259, 144), (212, 190), (209, 192), (226, 178), (221, 180), (219, 182)]),
            (1000, [(724, 316), (678, 362), (634, 366)]),
        ):
            assert min(map(sum, sums)) == expected
            for a, b in sums:
                assert f'{a}+{b}' in text
    assert '402' in TEXT and '1,001' in TEXT


def prices(rows):
    # Row = (load, offers). The empty branch cannot supply a child root.
    def cheapest(offers, caps):
        return min((t for p, t in offers if all(x <= y for x, y in zip(p, caps))),
                   default=float('inf'))

    def visit(n=8, a=10, b=10, c=10):
        return min(cheapest(xs, (a, b, c)) for k, xs in rows if k <= n)

    def both(a=10, u=9, v=9):
        # Common board BEFORE minimizing over boards.
        return min(cheapest(xs, (a,)) + cheapest(xs, (u, v))
                   for k, xs in rows if k <= 8)

    return [visit(), visit(b=8, c=7), visit(c=7), visit(2, c=7),
            visit(b=9, c=7), visit(2, b=9, c=7), visit(a=9, c=7),
            visit(b=8), visit(6, b=8), visit(6, a=9, b=8), visit(a=8), visit(6, a=8),
            both(), both(u=8, v=7), both(v=7), both(a=9, v=7), both(u=8), both(a=9, u=8)]


def test_different_cards_cannot_supply_the_two_minima():
    # The first row has the cheapest outgoing trip but can't use that slip back.
    rows = [(1, [((10,), 1), ((8,), 9)]), (1, [((8,), 3)])]
    assert prices(rows)[12] == 6  # Independently minimizing would give 1 + 3.


@pytest.mark.slow
def test_ten_prices(tmp_path):
    graph, paths = sides.generate(tmp_path, 10)
    assert len(graph) == 35030 and '35,030' in TEXT
    assert sum(map(len, paths.values())) == 354383 and '354,383' in TEXT
    src = (tmp_path / 'Sides10.v').read_text()
    assert src.count('Definition g5 : graph') == 1
    cells = sum(f.read_text().count('(Some ') for f in tmp_path.glob('G*.v'))
    assert cells == 2228485 and '2,228,485' in TEXT
    rows = [(n, tuple(paths[i].items())) for i, (n, top, _) in graph.items() if top]
    for n, xs in rows:
        assert n > 0 and xs
        assert all(n == len(p) and tuple(sorted(p, reverse=True)) == p for p, _ in xs)
    got = prices(rows)
    assert got == [144, 259, 209, 212, 219, 226, 221, 178, 180, 182, 190, 192,
                   316, 724, 634, 678, 362, 366]
    expected = re.search(r'Lemma printed .*?=\s*\[([\d;]+)\]', PROOF, re.S)
    assert got == list(map(int, expected[1].split(';')))
    visits = re.findall(r'&(\d+)&(\d+)', TEXT.split('What if I')[1])
    assert visits == [(str(n), str(v)) for n, v in zip(
        [8, 8, 8, 8, 8, 6, 2, 6, 8, 8, 2, 6], sum(zip(got[:6], got[6:12]), ()))]
    assert all(f'&{v}' in TEXT.split('What if I')[0] for v in got[12:])
