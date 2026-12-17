"""Replay the numbered positions without Coq's board, loader or path checker."""
from pathlib import Path
import re

import pytest

from research.uncomputation.tree_clock_tools.checked.check_meeting import distances, labels

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_clock_tools/checked"


def moves(name, file="CleanSeven.v"):
    src = (HERE / file).read_text()
    literal = re.search(rf"Definition {name} : list nat := \[([^]]+)\]", src)
    return [int(x) for x in literal[1].split(";")]


def under(side, sequence):
    return [i + (1 + side) * (1 << ((i + 1).bit_length() - 1)) for i in sequence]


def play(n, room, steps):
    live = set()
    for i in steps:
        assert 0 <= i < n
        if 2*i + 1 < n:
            assert {2*i + 1, 2*i + 2} <= live
        live ^= {i}
        assert len(live) <= room
    return live


def test_one_meeting_and_one_clean_root():
    paths = []
    boards = []
    for slots, size in ((9, 531), (10, 473)):
        p = under(0, moves(f"clean5_{slots}")) + under(1, moves(f"part{slots}")) + [0]
        assert len(p) == size
        boards.append(play(127, slots, p))
        paths.append(p)
    assert boards[0] == boards[1] and 0 in boards[0] and len(boards[0]) == 9
    front = under(0, moves("clean6_11", "Eleven.v")) + under(1, paths[1])
    rear = under(0, moves("clean6_10", "Both.v")) + under(1, paths[0])
    assert play(255, 11, front) == play(255, 10, rear)
    whole = front + [0] + rear[::-1]
    assert len(whole) == 2789 and play(255, 11, whole) == {0}
    with pytest.raises(AssertionError):
        play(255, 10, whole)
    with pytest.raises(AssertionError):
        play(255, 11, [0] + whole)


def test_spare_control_rejects_a_shortcut():
    # The shorter root visit fills all eight places.
    graph = {i: (1, False, [i+1]) for i in range(1, 185)}
    graph[184] = (8, True, [185])
    graph[185] = (7, True, [])
    assert distances(graph, 7).get(185) is None
    assert labels(graph)[0][185] == 184
    graph[184] = (7, True, [185])
    with pytest.raises(ValueError, match="spare-slot"):
        labels(graph)


@pytest.mark.parametrize("h,s,left_out,left_back,right_out,right_back,total", [
    (2, 5, 5, 5, 3, 3, 17),
    (3, 6, 15, 17, 10, 10, 53),
    (4, 7, 45, 53, 27, 29, 155),
    (5, 8, 115, 155, 74, 84, 429),
    (6, 10, 295, 339, 176, 190, 1001),
])
def test_clean_decomposition(h, s, left_out, left_back, right_out, right_back, total):
    # Recover both paths on each branch directly from an optimal complete
    # play. The mapping checks all four room limits and every vertex.
    if h == 2:
        half = under(0, [1, 2, 0, 2, 1]) + under(1, [1, 2, 0])
        walk = half + [0] + half[::-1]
    else:
        walk = moves(f"clean{h}_{s}", "Both.v" if h == 6 else "Small.v")
    assert len(walk) == total and walk.count(0) == 1
    n = 2**h - 1
    assert play(2*n+1, s, walk) == {0}
    cut = walk.index(0)
    for side, costs in enumerate(((left_out, left_back), (right_out, right_back))):
        inverse = {x: i for i, x in enumerate(under(side, range(n)))}
        out, back = ([inverse[x] for x in path if x in inverse]
                     for path in (walk[:cut], walk[:cut:-1]))
        assert (len(out), len(back)) == costs
        joint = play(n, s-side, out)
        assert joint == play(n, s-side-1, back)
        assert 0 in joint and len(joint) <= s-2
        if side == 0:
            assert joint == {0}
    assert right_out + right_back == total - left_out - left_back - 1
