"""Check the printed five walks against the independently compiled heap itinerary."""
from itertools import product
from pathlib import Path
import re
import subprocess

import pytest


ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "research/uncomputation/tree_clock_tools/checked"


def walk(h, slots, moves):
    limit = 2 ** (h + 1) - 1
    board = set()
    for v in moves:
        assert 0 <= v < limit
        if 2 * v + 2 < limit:
            assert {2 * v + 1, 2 * v + 2} <= board
        board.symmetric_difference_update({v})
        assert len(board) <= slots
        yield board.copy()


def embed(ancestor, steps):
    # Remove the leading 1 of each one-based heap address and prefix the
    # remaining directions with the address of this little tree's root.
    return [int(bin(ancestor + 1) + bin(v + 1)[3:], 2) - 1 for v in steps]


def test_printed_thirteen_places():
    tex = (ROOT / "monograph/sharing.tex").read_text()
    body = tex.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    assert re.findall(r"^[A-Z]$", body, re.M) == list("ABCDE")
    parts = re.split(r"^[A-E]$", body, flags=re.M)[1:]
    moves = []
    expected = ((4, 13, 97, 1), (4, 11, 51, 11), (4, 12, 99, 1),
                (4, 10, 52, 10), (5, 10, 140, 10))
    for part, (h, slots, count, final) in zip(parts, expected, strict=True):
        assert all(re.fullmatch(r"[0-9]{2}", pair) for pair in part.split())
        seq = list(map(int, part.split()))
        assert len(seq) == count
        boards = list(walk(h, slots, seq))
        assert 0 in boards[-1] and len(boards[-1]) == final
        moves.append(seq)
    a, b, c, d, e = moves
    outward = embed(3, a) + embed(4, b) + [1] + embed(4, b[::-1])
    other = embed(3, c) + embed(4, d) + [1] + embed(4, d[::-1])
    visit = embed(2, e)
    formal = (CHECKS / "Thirteen.v").read_text()
    for name, path in (("outward", outward), ("visit", visit), ("other_outward", other)):
        line = formal.split(f"Definition {name} ")[1].split(":= [")[1].split("].")[0]
        assert list(map(int, line.split(";"))) == path
    assert list(walk(6, 12, other))[-1] == {1, 3}
    trip = outward + visit + [0] + visit[::-1] + other[::-1]
    boards = list(walk(6, 13, trip))
    assert len(boards) == 685 and boards[-1] == {0}
    assert boards[199] == {1, 3}
    assert boards[480] == {0, 1, 3}
    assert len(boards[340]) == 13
    assert all(0 not in board for board in boards[:340])
    assert all(0 in board for board in boards[340:])


def saved_peaks(loads):
    high = {}
    for a in loads:
        high = {i: max(high.get(i, 0), a) for i in range(1, a + 1)}
    return high.items()


def grid(x, y, slots):
    # The two indices may advance independently. Do not use the peak test.
    reached = set()
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            if a + b <= slots and ((i, j) == (0, 0) or (i - 1, j) in reached
                                    or (i, j - 1) in reached):
                reached.add((i, j))
    return (len(x) - 1, len(y) - 1) in reached


def test_interleavings_with_dips_and_restarts():
    paths = [(0,) + tail for n in range(4) for tail in product(range(4), repeat=n)]
    for x, y in product(paths, repeat=2):
        px, py = saved_peaks(x), saved_peaks(y)
        required = max([max(x), max(y)] + [min(a + j, b + i)
                                          for i, a in px for j, b in py])
        assert grid(x, y, required)
        if required:
            assert not grid(x, y, required - 1)


def test_equal_peak_profiles_can_need_different_continuations():
    text = (ROOT / "research/uncomputation/tree-clock.md").read_text()
    section = text.split("## When equal loads hide a difference")[1].split("## ")[0]
    rows = [line.split("|")[1:4] for line in section.splitlines() if line.startswith("| 3,")]
    assert len(rows) == 2
    for (prefix, state, suffix), required in zip(rows, (6, 8), strict=True):
        first = list(map(int, prefix.split(",")))
        boards = list(walk(2, 4, first))
        assert [len(b) for b in boards] == [1, 2, 3, 4]
        start = boards[-1]
        assert start == set(map(int, state.strip().strip("{}").split(",")))
        moves = [int(t.strip().replace("−", "-")) for t in suffix.split(",")]
        assert len(moves) == required
        seen = list(walk(2, 4, first + list(map(abs, moves))))
        for old, move in zip(seen[3:-1], moves, strict=True):
            assert (abs(move) in old) == (move < 0)
        assert seen[-1] == {0, 1, 2, 6}
        layer = {frozenset(start)}
        for _ in range(required):
            assert all(0 not in b for b in layer)
            layer = {b ^ {v} for b in layer for v in range(7)
                     if (v in b or len(b) < 4) and
                     (v >= 3 or {2 * v + 1, 2 * v + 2} <= b)}
        assert any(0 in b for b in layer)


def test_eleven_turns():
    """Read the new trip independently of the program that found it."""
    tex = (ROOT / "monograph/sharing.tex").read_text()
    body = tex.split(r"\paragraph{The eleven turns.}")[1]
    block = body.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    turns = []
    for line in block.strip().splitlines():
        label, nums = line.split("|")
        if label.strip():
            assert int(label) == len(turns) + 1
            turns.append([])
        turns[-1].extend(map(int, nums.split()))
    trip = sum(turns, [])
    formal = (CHECKS / "Thirteen.v").read_text().split("Definition turns : list nat := [")[1]
    assert trip == list(map(int, formal.split("].")[0].split(";")))
    boards = list(walk(6, 13, trip))
    assert len(boards) == 667
    assert trip[326] == 0 and trip.count(0) == 1
    checkpoints = [
        (132, 13, {5, 13}), (160, 13, {7, 8, 9, 10}),
        (25, 13, {29, 30, 62}), (5, 12, {1}), (4, 12, {2, 6}),
        (1, 13, {0}), (4, 13, {2, 6}), (5, 13, {1}),
        (27, 13, {29, 30, 62}), (168, 13, {7, 8, 9, 10}), (136, 13, {5, 13}),
    ]
    start, expected = 0, set()
    for turn, (size, peak, changes) in zip(turns, checkpoints, strict=True):
        assert len(turn) == size
        assert max(map(len, boards[start:start+size])) == peak
        expected ^= changes
        start += size
        assert boards[start-1] == expected
    assert boards[-1] == {0}


def test_fourteen_places():
    tex = (ROOT / "monograph/sharing.tex").read_text()
    old, new = tex.split(r"\paragraph{Keep the change.}")
    formal = (CHECKS / "Thirteen.v").read_text()

    def numbers(name):
        raw = formal.split(f"Definition {name} ")[1].split(":= [")[1].split("].")[0]
        return list(map(int, raw.split(";")))

    block = new.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    turns = {}
    for row in block.strip().splitlines():
        key, nums = row.split("|")
        if key.strip():
            current = int(key)
            assert current not in turns
            turns[current] = []
        turns[current].extend(map(int, nums.split()))
    assert turns == {1: numbers("first14"), 11: numbers("last14")}
    assert (len(turns[1]), len(turns[11])) == (103, 109)
    assert "first14 ++ firstn 399 (skipn 132 turns) ++ last14" in formal
    middle = numbers("turns")[132:-136]
    assert len(middle) == 399 and 12 not in middle
    assert "The eleven turns." in old
    trip = turns[1] + middle + turns[11]
    boards = list(walk(6, 14, trip))
    assert len(trip) == 611 and trip[297] == 0 and trip.count(0) == 1
    assert boards[102] == {5, 12, 13} and boards[501] == {0, 5, 12, 13}
    assert all(12 in state for state in boards[102:502])
    assert max(map(len, boards[:103])) == max(map(len, boards[502:])) == 14
    assert len(boards[297]) == 14 and boards[-1] == {0}


def four_root_turns(stock):
    """Reconstruct the short walks independently from the diagram numbering."""
    if stock == 15:
        heading, names = "Fifteen pennies.", ("first_right", "last_right")
    else:
        assert stock in (16, 17, 18)
        heading, names = "Where would you put the sixteenth?", ("start_right", "finish_right")
    tex = (ROOT / "monograph/sharing.tex").read_text().split(r"\paragraph{" + heading + "}")[1]
    formal = (CHECKS / "Thirteen.v").read_text()
    right = [list(map(int, block.split(r"\end{verbatim}")[0].split()))
             for block in tex.split(r"\begin{verbatim}")[1:3]]
    for moves, name in zip(right, names, strict=True):
        raw = formal.split(f"Definition {name} ")[1].split(":= [")[1].split("].")[0]
        assert moves == list(map(int, raw.split(";")))

    def little(root, missing):
        sites = [root]
        for i in range(7):
            sites.extend([2*sites[i]+1, 2*sites[i]+2])
        before = [*range(7, 15), 5, 6, *range(11, 11+missing), 3, 4, 1, 2]
        moves = before + [0] + before[::-1]
        boards = list(walk(3, 15-missing, moves))
        assert len(boards) == 29+2*missing and boards[-1] == {0}
        assert max(map(len, boards)) == 15-missing
        return [sites[i] for i in moves]

    def left(supply):
        return sum((little(7+j, max(0, 15+j-supply)) for j in range(4)), [])

    if stock > 16:
        def prefix(room):
            drop = {16: (), 17: (11, 46), 18: (11, 15, 46, 79)}[room]
            r = [v for i, v in enumerate(right[0], 1) if i not in drop]
            return left(room) + r + ([3, 4, 1, 4, 2] if stock == 17 else [3, 4, 1, 2])
        return [prefix(stock), [0], prefix(stock - 1)[::-1]]

    shift = [3, 4, 1, 4, 3]
    turns = [left(stock), right[0], shift, [2], [0], [2, 14, 6, 14],
             shift, right[1], left(stock-1)[::-1]]
    return turns


def test_fifteen_places():
    turns = four_root_turns(15)
    assert list(map(len, turns)) == [128, 136, 5, 1, 1, 4, 5, 141, 136]
    trip = sum(turns, [])
    boards = list(walk(6, 15, trip))
    four = {7, 8, 9, 10}
    pause = four | {5, 6, 12, 13, 28, 29, 30, 62}
    assert len(trip) == 557 and trip[270] == 0 and trip.count(0) == 1
    assert boards[127] == four and boards[263] == pause
    assert boards[270] == pause | {0, 1, 2}
    assert boards[420] == four | {0} and boards[-1] == {0}
    assert max(map(len, boards[128:264])) == max(map(len, boards[280:421])) == 15


def test_sixteen_places():
    turns = four_root_turns(16)
    assert list(map(len, turns)) == [122, 121, 5, 1, 1, 4, 5, 124, 128]
    trip = sum(turns, [])
    boards = list(walk(6, 16, trip))
    four = {7, 8, 9, 10}
    pause = four | {5, 6, 11, 13, 26, 28, 29, 30, 62}
    assert len(trip) == 511 and trip[249] == 0 and trip.count(0) == 1
    assert boards[121] == four and boards[242] == pause
    assert boards[249] == pause | {0, 1, 2}
    assert boards[382] == four | {0} and boards[-1] == {0}
    assert max(map(len, boards[122:243])) == max(map(len, boards[259:383])) == 16


@pytest.mark.per_test_timeout(180)
@pytest.mark.parametrize("stock,total", [(15, 557), (16, 511)])
def test_find_four_roots(tmp_path, stock, total):
    exe = tmp_path / "find"
    subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    CHECKS.parent / "slot_walk.cpp", "-o", exe], check=True)
    args = [exe, str(stock)] + (["--compare"] if stock == 16 else [])
    result = subprocess.run(args, text=True, capture_output=True,
                            check=True, timeout=160)
    assert result.stderr.splitlines()[-1] == f"{total} moves, root alone"
    assert [list(map(int, row.split())) for row in result.stdout.splitlines()] == four_root_turns(stock)

    if stock == 16:
        rows = {}
        for line in result.stderr.splitlines():
            if line.startswith("left "):
                _, left, _, right, _, price, out, back = line.split()
                pair = int(left), int(right)
                assert pair not in rows
                assert int(price) == 122 + 128 + 2*(10-int(left)) + 1 + int(out) + int(back)
                rows[pair] = int(price)
        text = (CHECKS.parent / "four_roots.md").read_text()
        printed = (ROOT / "monograph/sharing.tex").read_text().split(
            r"\paragraph{Could I save two moves on my side?}")[1]
        table = [line.rstrip("\\&").split("&") for line in printed.splitlines()
                 if line.startswith(("5&", "6&", "7&"))]
        assert set(rows) == {(i, j) for i in (5, 6, 7) for j in range(1, 16-i)}
        for i in (5, 6, 7):
            row = [str(i)] + [str(rows[i, j]) for j in range(1, 16-i)]
            assert " ".join(row) in text.splitlines()
            assert table[i-5] == row
        assert sorted(rows.values())[:2] == [511, 515]
        assert rows[5, 10] == 511


@pytest.mark.parametrize("stock,total", [(17, 491), (18, 479)])
def test_extra_leaves(stock, total):
    turns = four_root_turns(stock)
    trip = sum(turns, [])
    boards = list(walk(6, stock, trip))
    assert len(trip) == total and trip.count(0) == 1
    assert max(map(len, boards)) == stock and boards[-1] == {0}
    assert len(boards[len(turns[0])]) == stock


def test_three_peak_loans():
    words = (CHECKS.parent / "reach_h6_s18.txt").read_text().split()
    assert words[-1] == "+*" and len(words) == 236
    numbers = [int("1" + w[1:].translate(str.maketrans("LR", "01")), 2) - 1
               for w in words[:-1]]
    formal = (CHECKS / "Peaks18.v").read_text().split(":= [")[1].split("].")[0]
    assert numbers == list(map(int, formal.split(";")))
    peak = [i for i, b in enumerate(walk(6, 18, numbers), 1) if len(b) == 18]
    assert peak == [200, 214, 230]
    other = numbers.copy()
    for tick, leaf in reversed(list(zip(peak, [93, 82, 85], strict=True))):
        other.insert(tick+1, leaf)
        other.insert(tick-1, leaf)
    trip = numbers + [0] + other[::-1]
    assert len(trip) == 477 and list(walk(6, 18, trip))[-1] == {0}
