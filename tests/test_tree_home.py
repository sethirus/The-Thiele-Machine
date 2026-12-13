"""Replay both halves at the same board, using heap-numbered children."""
from pathlib import Path
import re

import pytest

from research.uncomputation.decomposition import tree_return as tree


def test_foot_word():
    coq = Path(tree.__file__).with_name("TreeHome.v").read_text(encoding="utf-8")
    word = coq.split("Definition five_word : list nat := [", 1)[1].split("].", 1)[0]
    moves = tree.three_mark_foot5()
    assert moves == [int(n) for n in re.findall(r"\d+", word)]
    board = tree.Board(5, 7)
    board.run(moves[:-3])
    assert (board.held, board.marks) == ({2, 3}, 1)
    board.run(moves[-3:])
    assert (len(moves), board.held, board.marks, board.peak) == (275, {1}, 3, 7)


@pytest.mark.parametrize("foot", [4, 5])
def test_unfold_both_legs(foot):
    for height in range(foot + 1, 11):
        space, out, back = tree.closed_walk(height, foot)
        assert space == height + 2
        board = tree.Board(height, space)
        board.run(out)
        cost = max(1, height - 5) if foot == 4 else height - 3
        assert 1 in board.held and board.marks == cost
        board.run(back)
        assert not board.held and board.marks == cost + 1 and board.peak <= space
    # Refuse the first too-long free climb before expanding giant subtrees.
    with pytest.raises(ValueError, match="climb"):
        tree.closed_walk(foot + 2 ** (foot + 1), foot)


@pytest.mark.parametrize("h", range(36, 44))
def test_post_24_on_the_tree(h):
    # The cut starts with the same board as spine_marked. Use actual
    # heap indices for all moves above the foot, including both wipes.
    n = h - 4

    def vertex(j):
        return (1 << (n - j + 1)) - 1

    board = tree.Board(h, h + 2)
    sides = {2 * vertex(j) for j in range(1, n + 1)}
    stack = sides | {vertex(0)}
    board.held.update(stack)
    board.run(vertex(j) for j in tree.strip_clean(16, 5))
    board.run(vertex(16 + j) for j in tree.strip_clean(8, 4))
    assert board.held == stack | {vertex(16), vertex(24)}
    board.move(vertex(16))
    assert board.marks == 1
    last = [vertex(24 + j) for j in tree.strip_reach(n - 24, 4)]
    board.run(last)
    assert 1 in board.held and board.marks == 1
    if h == 43:
        assert len(board.held) == 45
    board.run(reversed(last))
    assert board.held == stack | {vertex(24)}
    board.move(2)
    board.run(vertex(j) for j in reversed(tree.strip_clean(24, 6)))
    assert board.held == stack - {2}
    assert board.marks == 2 and board.peak <= h + 2

    # With exactly one fewer occupied side root, undo the foot first,
    # then each side tree from the bottom up.
    board.held.remove(vertex(0))
    assert len(board.held) + 7 == h + 2
    for i in range(4, h - 1):
        board.held.remove(2 * vertex(i - 3))
        assert len(board.held) + i + 4 == h + 2
    assert not board.held


def test_stem_diagrams_match_the_rows():
    from research.uncomputation.decomposition.stem.diagram import BITS, diagram, read_rows

    rows = read_rows()
    assert len(rows) == 279411
    assert BITS == tuple(range(51, 20, -1)) + tuple(range(21))
    for budget, size, branches in [(0, 97675, 454), (1, 279411, 2526)]:
        selected = [board for board, cost in rows if cost <= budget]
        assert len(selected) == size
        nodes, root = diagram(selected)
        assert len(nodes) == branches
        index = {value: key for key, value in nodes.items()}

        def accepts(board):
            node = root
            while node >= 2:
                i, low, high = index[node]
                node = high if board & (1 << BITS[i]) else low
            return node == 1

        assert all(accepts(board) == (price <= budget) for board, price in rows)
        assert not accepts(1 << 51)
        assert index[root][0] == index[root][2] == 0


@pytest.mark.parametrize("bad", [
    [], [(0, 1)], [(0, 0), (0, 0)], [(0, 0), (4, 1), (2, 0)],
    [(0, 0), (1 << 52, 1)], [(0, 0), (255, 1)], [(0, 0), (2, 2)], None,
])
def test_damaged_stem_table(tmp_path, bad):
    import lzma
    import struct
    from research.uncomputation.decomposition.stem.diagram import read_rows

    path = tmp_path / "boards.xz"
    raw = b"?" if bad is None else b"".join(struct.pack("<QB", *row) for row in bad)
    path.write_bytes(lzma.compress(raw))
    with pytest.raises(ValueError):
        read_rows(path)
