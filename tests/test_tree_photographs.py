"""Read the actual photographs and replay the two finishes from heap moves."""
from pathlib import Path
import re

import pytest

from research.uncomputation.tree_clock_tools.checked import photographs as photos

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(photos.__file__).parent
TEXT = (ROOT / 'monograph/tree_join.tex').read_text()
TABLE = [tuple(map(int, row.replace('{,}', '').split('&')))
         for row in re.findall(r'^(1[012]&[0-9&{},]+)', TEXT, re.M)]


def move_list(file, name):
    raw = (HERE / file).read_text().split(f'Definition {name} : list nat := [')[1].split('].')[0]
    return list(map(int, raw.split(';')))


def play(moves, slots):
    occupied = set()
    for v in moves:
        assert 0 <= v < 63
        assert v >= 31 or {2*v+1, 2*v+2} <= occupied
        occupied ^= {v}
        assert len(occupied) <= slots
    return occupied


def test_two_photographs():
    orders = re.findall(r'^(\d+)\\text\{ moves (?:out|home)\}&([\d,]+)&([\d,]+)', TEXT, re.M)
    assert len(orders) == 2
    boards = []
    for cap, (d, left, right) in zip((10, 9), orders):
        moves = move_list('Album.v', f'photo{cap}')
        assert len(moves) == int(d)
        b = play(moves, cap)
        assert {1, 2} <= b and 0 not in b
        for side, line, count in [('0', left, 3), ('1', right, 6)]:
            places = [v for v in sorted(b) if bin(v+1)[3] == side]
            assert len(places) == count
            assert places == list(map(int, line.split(',')))
        boards.append(b)
    assert {3, 4} <= boards[0] and not {3, 4} <= boards[1]
    assert sum(int(t) for t, _, _ in orders)+1 == 291 < TABLE[0][-1]


def test_full_table_and_routes():
    assert [(s, r, c) for s, _, _, r, c in TABLE] == [
        (s, *limits) for s, limits in photos.CASES.items()]
    for s, _, _, r, c in TABLE:
        source = f'Finish{s}.v'
        visit = move_list(source, f'reach5_{s}')
        alone = move_list(source, f'clean5_{s}')
        assert len(visit) == r and 0 in play(visit, s)
        assert len(alone) == c and play(alone, s) == {0}
    assert '730,814 ordered lines' in TEXT
    assert '161 for a visit and 339' in TEXT
    assert '113 and 225' in TEXT


@pytest.mark.slow
@pytest.mark.parametrize('cap', [10, 11, 12])
def test_totals_on_paper(cap, tmp_path):
    labels = photos.generate_child(tmp_path, cap)
    [(cards, slips)] = [(n, m) for s, n, m, _, _ in TABLE if s == cap]
    assert len(labels) == cards
    assert sum(len(row) for row in labels.values()) == slips
    assert labels[1] == (((), 0),)
