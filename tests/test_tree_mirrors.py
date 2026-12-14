"""Compare the reduced search with all labelled boards through height three."""
from pathlib import Path
import subprocess

import pytest


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "research/uncomputation/tree_clock.cpp"


@pytest.fixture(scope="module")
def clocks(tmp_path_factory):
    executable = tmp_path_factory.mktemp("mirrors") / "clocks"
    subprocess.run(["g++", "-std=c++17", "-O2", str(SOURCE), "-o", str(executable)], check=True)
    return executable


def labelled(height, cap):
    """Use binary addresses, all earlier layers and no branch exchanges."""
    start = frozenset()
    layer = {start}
    seen = set(layer)
    depths = []
    reach = -1
    while layer:
        if reach < 0 and any(1 in b for b in layer):
            reach = len(depths)
        if frozenset({1}) in layer:
            return reach, len(depths), depths
        depths.append(len(layer))
        layer = {b ^ {v} for b in layer for v in range(1, 2 ** (height + 1))
                 if (v in b or len(b) < cap) and
                 (v >= 2 ** height or {2*v, 2*v+1} <= b)} - seen
        seen.update(layer)
    return reach, -1, depths


def check_play(height, cap, lines, clean):
    board = set()
    for tick, line in enumerate(lines, 1):
        number, change, load = line.split()
        assert int(number) == tick
        path = change[1:]
        assert path == "*" or (1 <= len(path) <= height and set(path) <= {"L", "R"})
        v = 1 if path == "*" else int("1" + path.translate(str.maketrans("LR", "01")), 2)
        assert v >= 2 ** height or {2*v, 2*v+1} <= board
        assert change[0] == ("-" if v in board else "+")
        board ^= {v}
        assert len(board) == int(load) <= cap
    assert 1 in board
    if clean:
        assert board == {1}


@pytest.mark.parametrize("height,cap", [(1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7)])
def test_mirrors_against_labelled_boards(clocks, height, cap):
    reach, clean, sizes = labelled(height, cap)
    if (height, cap) == (3, 5):
        source = (ROOT / "monograph/tree_swaps.tex").read_text()
        counts = source.split(r"\begin{gathered}", 1)[1].split(r"\end{gathered}", 1)[0]
        assert list(map(int, counts.strip().removesuffix(".").replace("\\", "").split(","))) == sizes[:reach + 1]
    argv = [clocks, str(height), str(cap)]
    summary = subprocess.check_output(argv, text=True).split()
    assert summary[4:8] == ["reach", str(reach), "clean", str(clean)]
    for goal, distance in (("reach", reach), ("clean", clean)):
        replay = subprocess.run([*argv, goal], capture_output=True, text=True)
        if distance == -1:
            assert replay.returncode == 3 and replay.stderr.strip() == "unreachable"
            assert not replay.stdout
        else:
            replay.check_returncode()
            *steps, result = replay.stdout.splitlines()
            assert result.split() == summary
            assert len(steps) == distance
            check_play(height, cap, steps, goal == "clean")


@pytest.mark.parametrize("height,reach,clean", [(3, 6, 7), (4, 8, 9), (5, 13, 13),
                                                 (6, 18, 19), (7, 26, 27)])
def test_fast_lists(height, reach, clean):
    """Replay the literal Coq prefixes without evaluating any Coq expressions."""
    tools = SOURCE.parent / "tree_clock_tools"
    text = (tools / "checked/Fast.v").read_text()
    raw = text.split(f"Definition work{height} : list nat := [", 1)[1].split("].", 1)[0]
    moves = [int(x) for x in raw.split(";")]
    nodes = 2 ** (height + 1) - 1

    def replay(prefix, cap, finish):
        board = set()
        last_lift = None
        for tick, place in enumerate(prefix):
            assert 0 <= place < nodes
            if 2 * place + 1 < nodes:
                assert {2 * place + 1, 2 * place + 2} <= board
            if place in board:
                last_lift = tick
            board ^= {place}
            assert len(board) <= cap
        assert 0 in board
        if finish:
            assert board == {0}
            assert len(prefix) == 4 * nodes - 1 - 2 * cap
        else:
            assert len(prefix) == 2 * nodes - cap
        return last_lift

    last = replay(moves + [0], reach, False)
    if height >= 6:
        original = (tools / f"reach_h{height}_s{reach}.txt").read_text().split()
        assert original[-1] == "+*"
        paths = [bin(v + 1)[3:].translate(str.maketrans("01", "LR")) for v in moves]
        assert [word[1:] for word in original[:-1]] == paths
    if reach != clean:
        assert last is not None
        assert f"firstn {last} work{height} ++ skipn {last + 1} work{height}" in text
        moves.pop(last)
        replay(moves + [0], clean, False)
    replay(moves + [0] + moves[::-1], clean, True)
