"""Independently check the drop merge and guard a failed pruning rule."""
from pathlib import Path
import subprocess
import sys

TOOLS = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_clock_tools"
SOURCE = TOOLS / "thresholds/reports.cpp"


def table(source, tmp_path):
    exe = tmp_path / "thresholds"
    subprocess.run(["g++", "-O2", "-std=c++17", str(source), "-o", str(exe)], check=True)
    rows = subprocess.check_output([str(exe)], text=True)
    return [tuple(map(int, line.split())) for line in rows.splitlines()]


def test_two_independent_recursions(tmp_path):
    result = table(SOURCE, tmp_path)
    assert result == list(zip(range(1, 10), (3, 4, 6, 8, 13, 18, 26, 36, 52),
                              (3, 5, 7, 9, 13, 19, 27, 37, 53)))
    # The existing list algorithm uses explicit matching paths for pruning.
    lines = subprocess.check_output([sys.executable, "thr4.py", "5", "13"],
                                    cwd=TOOLS, text=True).splitlines()
    assert result[:5] == [tuple(int(row.split()[j]) for j in (0, 2, 4)) for row in lines]


def test_dropping_the_terminal_condition_breaks_the_count(tmp_path):
    # Reproduce the discarded shortcut only in the temporary copy.
    guard = "if (permanent() != other.permanent()) return false;"
    original = SOURCE.read_text()
    assert original.count(guard) == 1
    mutant = tmp_path / "merged.cpp"
    mutant.write_text(original.replace(guard, "").replace("heights = 9", "heights = 3"))
    assert table(mutant, tmp_path)[-1] == (3, 7, 8)


def test_parent_placement_and_lifts():
    from itertools import product

    def reports(xs):
        return {(i, u) for pos, count in enumerate(xs)
                for i in range(min(xs[pos:]) + 1) for u in range(count + 1)}

    for n in range(4):
        for loads in product(range(4), repeat=n):
            old = (0, *loads)
            top = old[-1] + 1
            earlier = reports(old)
            for end in range(top + 1):
                actual = reports(old + tuple(range(top, end - 1, -1)))
                expected = {(i, u) for i, u in earlier if i <= end}
                expected.update(product(range(end + 1), range(top + 1)))
                assert actual == expected


def test_both_endpoint_conditions_matter():
    # Dipping below the last load breaks the old floor. An intervening
    # load above the first one adds a new high.
    def has(xs, floor, high):
        return any(u >= high and min(xs[j:]) >= floor for j, u in enumerate(xs))

    old = (0, 1, 2, 1)
    assert has(old, 1, 2)
    assert not has(old + (2, 1, 0, 1), 1, 2)
    assert not has(old, 1, 3)
    assert has(old + (2, 3, 2, 1), 1, 3)


def test_reconstruct_and_replay_both_clocks(tmp_path):
    import pytest
    from research.uncomputation.tree_clock_tools.checked.check_tall import prefixes

    table(SOURCE, tmp_path)
    text = subprocess.check_output([tmp_path / "thresholds", "--plays"], text=True)
    for h, s, clean, before in prefixes(text):
        n = (1 << (h+1)) - 1
        moves = before + [0] + (before[::-1] if clean else [])
        assert len(moves) == (4*n-1-2*s if clean else 2*n-s)
        board, peak = set(), 0
        for v in moves:
            if 2*v+1 < n:
                assert {2*v+1, 2*v+2} <= board
            board.symmetric_difference_update([v])
            peak = max(peak, len(board))
        assert peak == s
        assert 0 in board
        assert len(board) == (1 if clean else s)
    with pytest.raises(ValueError, match="both prefixes"):
        list(prefixes(text.split("\n", 1)[1]))
    with pytest.raises(ValueError, match="wrong height"):
        list(prefixes(text.replace("1 3 ", "1 2 ", 1)))
    with pytest.raises(ValueError, match="bad prefix"):
        list(prefixes(text.replace("1 3 ", "1 3 0 ", 1)))
