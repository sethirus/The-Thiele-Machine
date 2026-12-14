"""Independent checks of the budget and last-full-branch argument."""
from collections import deque
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "research/uncomputation/tree_clock_tools/checked"


def moves(name, key):
    data = (PROOFS / name).read_text()
    raw = re.search(rf"{key} : list nat := \[([^\]]+)\]", data)[1]
    return list(map(int, raw.split(";")))


def test_last_nine_on_the_witness():
    left = moves("Both.v", "clean6_10")
    right = moves("Visit.v", "reach6_9") + [14]
    a, b = set(), set()
    frames = []
    for vertex in left + right:
        active = a if len(frames) < len(left) else b
        if vertex < 63:
            assert {2*vertex+1, 2*vertex+2} <= active
        active.symmetric_difference_update({vertex})
        assert len(a) + len(b) <= 10
        frames.append((a.copy(), b.copy()))
    assert 0 in a and 0 in b and len(a) + len(b) == 9
    last = max(i for i, (x, y) in enumerate(frames) if 9 in (len(x), len(y)))
    assert last == 1531 and frames[last][0] == {0} and len(frames[last][1]) == 9
    assert len(left) == 1001 and len(right) == 532 and len(frames) + 1 == 1534


def test_switching_and_empty_restarts_on_a_smaller_tree():
    # Height three, five places. Search to the first root placement.
    # Keep a flag for whether the last 4+1 had its singleton on a branch
    # root. A flag for a new full branch overwrites the previous one.
    # An empty restart may invalidate the argument for a shortest path.
    def side(v):
        while v > 2:
            v = (v - 1) // 2
        return v

    first = (frozenset(), None)
    queue = deque([first])
    dist = {first: 0}
    costs = {}
    while queue:
        board, flag = queue.popleft()
        d = dist[board, flag]
        if {1, 2} <= board and len(board) <= 4:
            costs.setdefault(flag, d + 1)
        for v in range(1, 15):
            if v < 7 and not {2*v+1, 2*v+2} <= board:
                continue
            q = board ^ {v}
            if len(q) > 5:
                continue
            left = {i for i in q if side(i) == 1}
            right = q - left
            value = flag
            if len(left) == 4:
                value = right == {2}
            if len(right) == 4:
                value = left == {1}
            if (q, value) not in dist:
                dist[q, value] = d + 1
                queue.append((q, value))
    assert costs == {True: 29}
    assert any(flag is False for _, flag in dist)


def test_wrong_stock_and_its_correction():
    book = (ROOT / "monograph/tree_seven.tex").read_text()
    spec = (ROOT / "monograph/thiele_machine_math_spec.tex").read_text()
    text = (ROOT / "monograph/monograph.tex").read_text()
    paper = (ROOT / "research/papers/room_time_erasure.tex").read_text()
    for edition in (text, spec):
        assert edition.count(r"\input{tree_seven.tex}") == 1
        assert edition.index("tree_spare.tex") < edition.index("tree_seven.tex")
    assert "cleans the left child alone in the least clean room" not in spec
    assert "using up to $S$ pennies" in spec
    assert "429+190+1=620" in book and "429+190+1=620" in spec
    assert "429+190+1>531" in paper and "1001+532+1=1534" in paper
    assert 429 + 190 + 1 == 620 > 531 == 339 + 191 + 1
