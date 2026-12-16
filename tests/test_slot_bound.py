"""Check the discounted clock against actual boards, including failed visits."""
from pathlib import Path
import subprocess

import pytest

SOURCE = (Path(__file__).resolve().parents[1] /
          "research/uncomputation/tree_clock_tools/slot_bound.cpp")


@pytest.fixture(scope="module")
def clock(tmp_path_factory):
    exe = tmp_path_factory.mktemp("slots") / "clock"
    subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    str(SOURCE), "-o", str(exe)], check=True)
    return exe


def plain(height, stock):
    """No cards, swaps, clipping, assumed peak or final fork."""
    leaves = (1 << height) - 1
    masks = [(1 << k, 3 << (2*k + 1) if k < leaves else 0)
             for k in range(2*leaves + 1)]
    # Every toggle is its own inverse. Grow the smaller frontier one
    # full layer at a time, stopping at the first intersection.
    left, right, seen_l, seen_r = {0}, {1}, {0}, {1}
    steps = 0
    while left and right:
        if len(left) > len(right):
            left, right, seen_l, seen_r = right, left, seen_r, seen_l
        layer = set()
        steps += 1
        for board in left:
            full = board.bit_count() == stock
            for toggle, need in masks:
                if (full and not board & toggle) or board & need != need:
                    continue
                other = board ^ toggle
                if other in seen_r:
                    return str(steps)
                if other not in seen_l:
                    layer.add(other)
        seen_l.update(layer)
        left = layer
    return "unreachable"


def run(clock, height, stock, width):
    lines = subprocess.check_output(
        [clock, str(height), str(stock), str(width), "--audit"], text=True).splitlines()
    assert lines[-1].startswith("lower ")
    return lines[-1].split()[1]


@pytest.mark.parametrize("h,stock", [(2, 4), (2, 5), (2, 6), (3, 5), (3, 6),
                                     (3, 7), (3, 8), pytest.param(4, 7, marks=pytest.mark.per_test_timeout(120))])
def test_actual_boards(clock, h, stock):
    exact = plain(h, stock)
    assert run(clock, h, stock, min(stock-1, 6)) == exact
    if exact != "unreachable":
        bounds = [int(run(clock, h, stock, k)) for k in range(1, 4)]
        assert bounds == sorted(bounds)
        assert bounds[-1] <= int(exact)


@pytest.mark.parametrize("stock,expected", enumerate([339, 295, 261, 241, 225], 9))
def test_height_five_checked_clocks(clock, stock, expected):
    assert run(clock, 5, stock, 4) == str(expected)


@pytest.mark.parametrize("args", [("6", "14", "4"), ("3", "4", "4"),
                                  ("3", "5", "0"), ("6j", "10", "4")])
def test_unsupported(clock, args):
    assert subprocess.run([clock, *args], capture_output=True).returncode != 0


@pytest.mark.per_test_timeout(20 * 60)
def test_thirteen_place_lower_bound(clock):
    """Rebuild the complete table and run the independent inequalities."""
    result = subprocess.run([clock, "6", "13", "5", "--audit"], capture_output=True,
                            text=True, check=True, timeout=19 * 60)
    bills = [713, 671, 675, 667, 667, 667]
    assert result.stdout.splitlines() == [
        *(f"load {i} {t}" for i, t in enumerate(bills, 1)), "lower 667"]
    book = (SOURCE.parents[3] / "monograph/sharing.tex").read_text()
    assert "moves&" + "&".join(map(str, bills)) in book.splitlines()
    rows = result.stderr.splitlines()
    for height, row in enumerate(rows[:5], 1):
        h, cells, cards, edges = map(int, row.split()[1::2])
        assert h == height
        assert f"{h} & {cells:,} & {cards:,} & {edges:,}" in book
    assert rows[5:] == ["retained offers 14058017", "checked cards, offers and conflicts"]
    assert "14,058,017 surviving offers" in book
