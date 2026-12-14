"""Read the examples as printed and cross-check the certificate generator."""
from pathlib import Path
import re
import subprocess
from collections import deque

from research.uncomputation.tree_clock_tools.checked.make_bounds import CASES, combine, leaf_cards

ROOT = Path(__file__).resolve().parents[1]
TEXT = (ROOT / "monograph/tree_labels.tex").read_text()
TOOLS = ROOT / "research/uncomputation/tree_clock_tools"


def first_arrivals(slots):
    seen = {frozenset(): 0}
    queue = deque(seen)
    while queue:
        board = queue.popleft()
        for v in range(1, 8):
            if v < 4 and not {2*v, 2*v+1} <= board:
                continue
            nxt = board ^ {v}
            if len(nxt) <= slots and nxt not in seen:
                seen[nxt] = seen[board] + 1
                queue.append(nxt)
    return seen


def test_pocket_walks():
    six, five = first_arrivals(6), first_arrivals(5)
    for name, stock, expected in [('A', 5, 9), ('B', 6, 11)]:
        line = next(line for line in TEXT.splitlines() if line.lstrip().startswith(name + '&'))
        moves = [int(s) for s in line.rstrip('\\').split('&')[1:]]
        board, peak = set(), 0
        for v in moves:
            assert 1 <= v <= 7
            assert v >= 4 or {2*v, 2*v + 1} <= board
            board ^= {v}
            peak = max(peak, len(board))
        stated = TEXT.split(name + r'=\{', 1)[1].split(r'\}', 1)[0]
        assert board == set(map(int, stated.split(',')))
        assert peak == stock
        assert six[frozenset(board)] == len(moves) == 9
        assert five[frozenset(board)] == expected


def cards(h, s, k):
    graph = leaf_cards()
    for height in range(1, h+1):
        graph, lines, labels = combine(graph, s, k if height < h else 1)
    times = [(n, labels[i]) for i, (n, b, _) in graph.items() if b]
    return len(lines), min(d for _, d in times), min((d for n, d in times if n == 1), default=None)


def test_card_table_and_false_shortcut():
    table = TEXT.split(r'\text{top lines}', 1)[1].split(r'\end{array}', 1)[0]
    rows = [r.replace('{,}', '').rstrip('\\').split('&') for r in table.splitlines()
            if r and r[0].isdigit()]
    assert [tuple(map(int, row[:3])) for row in rows] == list(CASES)
    for h, s, k, count, visit, clean in rows:
        goal = None if clean == r'\text{impossible}' else int(clean)
        assert cards(int(h), int(s), int(k)) == (int(count), int(visit), goal)
    assert cards(3, 6, 1) == (662, 24, 51)


def test_two_independent_searches(tmp_path):
    # The C++ program uses only child swaps. The lower certificate deliberately
    # allows additional moves. Check that the printed endpoints agree.
    exe = tmp_path / 'search'
    subprocess.run(['g++', '-std=c++17', '-O2', str(TOOLS.parent / 'tree_clock.cpp'),
                    '-o', str(exe)], check=True)
    proof = (TOOLS / 'checked/Small.v').read_text()
    rows = re.findall(r'Theorem time\d_\d : exact_times (\d+) (\d+) (\d+) (None|\(Some \d+\))\.', proof)
    assert [(int(h), int(s)) for h, s, _, _ in rows] == [
        (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (4, 9), (5, 8)]
    for h, s, visit, clean in rows:
        result = subprocess.check_output([exe, h, s], text=True).split()
        expected = '-1' if clean == 'None' else clean[6:-1]
        assert result[4:8] == ['reach', visit, 'clean', expected]


def test_shortcut_needs_both_free_changes():
    """Replay the star rows on physical places. Each star swaps A with B."""
    code = (TOOLS / "checked/Pocket.v").read_text()
    printed = TEXT.split(r'\begin{array}{r|rrrrrrrrrrrrrrl}')[1].split(r'\end{array}')[0]
    states = {14: ({1, 2, 3, 6, 7}, {1, 2, 5, 6, 7}, 6),
              42: ({1, 2, 5, 6, 7}, {1, 2, 3, 6, 7}, 1)}
    places = [2, 4, 5, 8, 9, 10, 11]
    board, moves, slides = set(), [], []
    for line in printed.strip().splitlines():
        start, *cells = line.rstrip('\\').split('&')
        assert int(start) == len(moves) + 1
        for cell in filter(None, cells):
            if cell == r'\star':
                a, b, spare = states[len(moves)]
                slides.append(len(moves))
                assert board == {places[i-1] for i in a} | {spare}
                board ^= {5, 9}
                assert board == {places[i-1] for i in b} | {spare}
            else:
                v = int(cell)
                assert 1 <= v <= 15
                assert v >= 8 or {2*v, 2*v+1} <= board
                board ^= {v}
                assert len(board) <= 6
                moves.append(v-1)
    assert slides == [14, 42]
    assert len(moves) == 51 and board == {1}
    for name, block in [('first14', moves[:14]), ('middle28', moves[14:42]), ('last9', moves[42:])]:
        raw = code.split(f'Definition {name} := [')[1].split('].')[0]
        assert list(map(int, raw.split(';'))) == block
