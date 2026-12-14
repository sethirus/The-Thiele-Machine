"""Check the meeting load in the book separately from the peak reached earlier."""
from pathlib import Path
import re

import pytest

from research.uncomputation.tree_clock_tools.checked import nine_slots as nine

HERE = Path(nine.__file__).parent
ROOT = HERE.parents[3]
TEXT = (ROOT / 'monograph/tree_spare.tex').read_text()


def moves(module, key):
    data = (HERE / module).read_text()
    raw = re.search(rf'{key} : list nat := \[([^\]]+)\]', data)[1]
    return list(map(int, raw.split(';')))


def replay(n, steps, supply):
    board = set()
    for vertex in steps:
        assert 0 <= vertex < n
        children = {2 * vertex + 1, 2 * vertex + 2}
        assert min(children) >= n or children <= board
        board ^= {vertex}
        assert len(board) <= supply
        yield board.copy()


def test_spare_is_only_needed_at_the_handoff():
    sequence = moves("Visit.v", "reach6_9") + [14]
    boards = list(replay(127, sequence, 9))
    assert len(boards) == 532
    assert all(0 not in b for b in boards[:530])
    assert boards[-2] == {0, 1, 2, 5, 13, 14, 29, 30, 61}
    assert ','.join(map(str, sorted(boards[-2]))) in TEXT
    assert boards[-1] == boards[-2] - {14} and len(boards[-1]) == 8
    assert {29, 30} <= boards[-1]
    assert max(map(len, boards)) == 9
    for name in ('monograph.tex', 'thiele_machine_math_spec.tex'):
        src = (ROOT / 'monograph' / name).read_text()
        assert src.count(r'\input{tree_spare.tex}') == 1
        assert 'never more than eight down' not in src
    assert '192+339' in TEXT and '1{,}001+532+1=1{,}534' in TEXT


def test_taller_tree_whole_walk():
    def under(branch, v):
        # Prefix one direction to the path from the local root.
        return int('1' + branch + bin(v + 1)[3:], 2) - 1

    left = [under('0', v) for v in moves('Both.v', 'clean6_10')]
    right = [under('1', v) for v in moves('Visit.v', 'reach6_9') + [14]]
    boards = list(replay(255, left + right + [0], 10))
    assert len(boards) == 1534
    assert boards[1000] == {1}
    assert len(boards[-3]) == 10 and {1, 2} <= boards[-3]
    assert len(boards[-2]) == 9 and {1, 2} <= boards[-2]
    assert boards[-1] == boards[-2] | {0}


@pytest.mark.slow
def test_peak_column_with_six_still_down(tmp_path):
    graph, _ = nine.sides(tmp_path)
    paths = nine.branch(graph)
    def price(limit):
        return min(t for i, (n, top, _) in graph.items() if top and n <= limit
                   for p, t in paths[i].items() if p[0] <= 8)
    assert [price(n) for n in (7, 6)] == [191, 192]
    assert 1 + min(price(6) + 339, 429 + 165) == 532
