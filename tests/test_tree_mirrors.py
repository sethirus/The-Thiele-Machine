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
