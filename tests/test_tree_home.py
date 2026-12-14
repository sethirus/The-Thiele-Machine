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


@pytest.mark.parametrize("status, output, error", [
    (1, "none\n", "failed"), (2, "none\n", ""), (-9, "", ""),
    (0, "none\n", ""), (0, "ok\n1 3\n1\n", ""),
    (0, "ok\n1 4 4\n1\n", ""), (0, "ok\n1 4\n0\n", ""),
])
def test_search_errors_cannot_exclude_board(monkeypatch, status, output, error):
    import subprocess
    from research.uncomputation.decomposition import tree_stack_return as stack

    def response(command, **options):
        return subprocess.CompletedProcess(command, status, output, error)

    monkeypatch.setattr(stack.subprocess, "run", response)
    with pytest.raises((subprocess.CalledProcessError, ValueError)):
        stack.strip_plays("strip_return", 4)


@pytest.mark.per_test_timeout(180)
def test_return_intersections(tmp_path):
    import subprocess
    from research.uncomputation.decomposition import tree_stack_return as stack

    source = Path(stack.__file__).with_name("strip_return.cpp")
    exe = tmp_path / "strip_return"
    subprocess.run(["g++", "-std=c++17", "-O2", str(source), "-o", str(exe)], check=True)
    for args in [[], ["5", "1"], ["5", "66"], ["5x", "39"], ["5", "39", "38"]]:
        result = subprocess.run([exe, *args], capture_output=True, text=True)
        assert result.returncode == 2 and result.stderr and not result.stdout
    counts = subprocess.check_output([exe, "5", "34", "40"], text=True)
    assert counts.splitlines() == [
        f"N={n} usable boards {count}"
        for n, count in enumerate([98, 61, 33, 15, 4, 1, 0], start=34)
    ]
    assert stack.strip_plays(exe, 40) is None
    assert stack.run(43, exe)


@pytest.mark.per_test_timeout(180)
def test_long_table_structure():
    from research.uncomputation.decomposition.stem.diagram import (
        LONG_BITS, LONG_TABLE, diagram, read_rows,
    )

    rows = read_rows(LONG_TABLE, bits=LONG_BITS, budget=2)
    assert [sum(price == w for _, price in rows) for w in range(3)] == [4137, 36508, 1153555]
    # The two budgets can have the same tree footprint. On the high
    # end of the strip every footprint must be reachable for free.
    mask = (1 << 15) - 1
    free = {b for b, price in rows if price == 0}
    assert all(b <= mask and not b & 1 for b in free)
    high = [b for b, _ in rows if b >> (15 + 39 - 1)]
    assert len(high) == 7472
    assert all((b & mask) in free for b in high)
    assert sum(1 for b, _ in rows if b >> (15 + 38 - 1) and (b & mask) not in free) == 1
    assert LONG_BITS == (*range(61, 14, -1), *range(15))
    for budget, count in enumerate([512, 2618, 14594]):
        nodes, root = diagram([b for b, price in rows if price <= budget], LONG_BITS, dense=True)
        assert len(nodes) == count
        index = {value: key for key, value in nodes.items()}
        # A missing level would make taking the next edge directly unsound.
        for i, low, high in index.values():
            for child in (low, high):
                assert child < 2 or index[child][0] == i + 1
        assert index[root][0] == index[root][2] == 0
        for board, price in rows:
            node = root
            while node >= 2:
                i, low, high = index[node]
                node = high if board & (1 << LONG_BITS[i]) else low
            assert node == int(price <= budget)


@pytest.mark.parametrize("height", range(6, 13))
def test_one_spare_leaves_only_the_root(height):
    # Force the construction to start with the extra slot, and check
    # that it is actually needed on these small instances.
    room = height + 3
    board = tree.Board(height, room)
    board.run(tree.one_mark_clean(height, room))
    assert board.held == {1}
    assert board.marks == 1
    assert board.peak == room


@pytest.mark.parametrize("h", range(44, 67))
def test_side_exchange_return(h):
    """Check the actual spine moves and each clean call's available room."""
    n = h - 4

    def vertex(j):
        return (1 << (n - j + 1)) - 1

    board = tree.Board(h, h + 2)
    stack = {2 * vertex(j) for j in range(1, n + 1)} | {vertex(0)}
    board.held.update(stack)
    first = [vertex(j) for j in tree.strip_reach(30, 5)]
    board.run(first)
    assert board.held == stack | {vertex(j) for j in (16, 24, 28, 30)}
    board.move(vertex(31))
    side = 2 * vertex(31)
    board.move(side)
    board.run(reversed(first))
    assert board.held == (stack - {side}) | {vertex(31)}
    last = [vertex(31 + j) for j in tree.strip_reach(n - 31, 5)]
    board.run(last)
    assert 1 in board.held and board.marks == 1
    board.run(reversed(last))
    board.move(vertex(31))
    board.move(2)
    assert board.marks == 3 and board.peak == h + 2
    assert board.held == stack - {side, 2}

    # Each call starts by removing its root from the count of held coins.
    # Coq proves the calls, so we needn't expand trees with 2**65 leaves.
    board.held.remove(vertex(0))
    assert h + 2 - len(board.held) >= 7
    for j in range(1, n):
        if j != 31:
            board.held.remove(2 * vertex(j))
            assert h + 2 - len(board.held) >= (j + 3) + 4
    assert not board.held


def test_bare_foot_at_39():
    from research.uncomputation.decomposition.stem.diagram import LONG_BITS, LONG_TABLE, read_rows

    rows = read_rows(LONG_TABLE, bits=LONG_BITS, budget=2)
    zero = {board for board, price in rows if price == 0}
    assert not any(board & 1 for board in zero)
    high = [board % (1 << 15) for board, _ in rows if board >= 1 << 53]
    assert (len(high), len(set(high))) == (7472, 12)
    assert set(high) <= zero
    earlier = {board % (1 << 15) for board, _ in rows if board >= 1 << 52}
    assert earlier - zero == {6}


def test_last_mark_on_the_strip():
    """Direct list construction from the printed proof, independent of Coq's diagrams."""
    from research.uncomputation.decomposition.stem.diagram import LONG_BITS, LONG_TABLE, read_rows

    # No limit on the length of the strip here. Find the first excluded square.
    free = {0}
    pending = [0]
    while pending:
        board = pending.pop()
        supported = (board << 1) | 1
        if board.bit_count() == 6:
            supported &= board
        while supported:
            bit = supported & -supported
            supported ^= bit
            new = board ^ bit
            if new not in free:
                free.add(new)
                pending.append(new)
    assert len(free) == 1_626_196
    assert max(free).bit_length() == 63

    rows = read_rows(LONG_TABLE, bits=LONG_BITS, budget=2)
    zero = {b for b, price in rows if price == 0}
    assert len(rows) == 1_194_200 and len(zero) == 4_137
    assert all(b < 2**15 and not b & 1 for b in zero)
    attempts = 0
    for board, _ in rows:
        assert board < 2**61
        occupied = board
        while True:
            bit = occupied & -occupied  # zero also checks an invisible lift
            strip, foot = divmod(board ^ bit, 1 << 15)
            if strip not in free and foot not in zero:
                pytest.fail(f"Discarding {bit} from {board} evades both tests")
            attempts += 1
            if not bit:
                break
            occupied ^= bit
    assert attempts == sum(b.bit_count() + 1 for b, _ in rows)
