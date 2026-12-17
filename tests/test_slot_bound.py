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


@pytest.mark.parametrize("args", [("6", "15", "10", "--audit-ten"), ("6", "16", "9", "--audit-ten"),
                                  ("6", "16", "9", "--audit-chained"), ("6", "17", "8", "--audit-chained"),
                                  ("5", "17", "9", "--audit-chained"), ("6", "17", "4"), ("6", "17", "8"), ("6", "17", "9", "--audit"),
                                  ("5", "17", "8", "--audit"), ("6", "17", "8", "--audit-refined"),
                                  ("6", "14", "10"), ("3", "5", "4", "--audit-refined"), ("3", "4", "4"),
                                  ("3", "5", "0"), ("6j", "10", "4")])
def test_unsupported(clock, args):
    assert subprocess.run([clock, *args], capture_output=True).returncode != 0


@pytest.mark.per_test_timeout(20 * 60)
@pytest.mark.parametrize("stock,width,bills,offers", [
    (13, 5, [713, 671, 675, 667, 667, 667], 14058017),
    (14, 7, [679, 631, 617, 615, 611, 613], 44409519),
    (15, 9, [671, 617, 575, 559, 557, 557, 557], 117576822),
])
def test_last_placement_bound(clock, stock, width, bills, offers):
    """Rebuild the complete table and run the independent inequalities."""
    result = subprocess.run([clock, "6", str(stock), str(width), "--audit"], capture_output=True,
                            text=True, check=True, timeout=19 * 60)
    assert result.stdout.splitlines() == [
        *(f"load {i} {t}" for i, t in enumerate(bills, 1)), f"lower {min(bills)}"]
    book = (SOURCE.parents[3] / "monograph/sharing.tex").read_text()
    heading = "nine peaks" if stock == 15 else "moves"
    assert heading + "&" + "&".join(map(str, bills)) in book.splitlines()
    rows = result.stderr.splitlines()
    for height, row in enumerate(rows[:5], 1):
        h, cells, cards, edges = map(int, row.split()[1::2])
        assert h == height
        if stock == 15 and height == 5:
            assert (cells, cards, edges) == (54898507, 628388, 7371356)
            for number in (cells, cards, edges):
                assert f"{number:,}" in book
        else:
            assert f"{h} & {cells:,} & {cards:,} & {edges:,}" in book
    assert rows[5:] == [f"retained offers {offers}", "checked cards, offers and conflicts"]
    assert f"{offers:,} surviving offers" in book


@pytest.mark.parametrize("stock,width", [(9, 8), (10, 9), (11, 9), (16, 9)])
def test_long_words(clock, stock, width):
    assert run(clock, 3, stock, width) == plain(3, stock)


def test_sixteen_report_reader():
    """A headline minimum alone must never discharge the table check."""
    from research.uncomputation.tree_clock_tools.check_sixteen import BOOK, compare

    text = BOOK.read_text().split(r"\paragraph{Can we answer one question before the other?}")[1]
    report = """height 1 cells 6 cards 6 arcs 10
height 2 cells 42 cards 36 arcs 108
height 3 cells 1332 cards 365 arcs 1654
height 4 cells 114149 cards 13353 arcs 107444
height 5 cells 80353148 cards 427161 arcs 5327082
retained offers 140390090
load 1 665
load 2 607
load 3 553
load 4 511
load 5 507
load 6 507
load 7 509
checked cards, offers and conflicts
lower 507"""
    assert compare(report, "eight peaks", text) == 507
    ten = (report.replace("427161", "1384964").replace("5327082", "17035488")
           .replace("140390090", "211682468").replace("load 4 511", "load 4 513")
           .replace("507", "511").replace("509", "511"))
    assert compare(ten, "ten peaks", text) == 511
    with pytest.raises(ValueError):
        compare(ten.replace("511", "509"), "ten peaks", text.replace("511", "509"))
    for damaged in (report.replace("665", "663"), report.replace("427161", "427160"),
                    report.replace("140390090", "140390089"), report.replace("checked", "missing"),
                    report.replace("lower 507", "lower 505"), report.splitlines()[-1]):
        with pytest.raises(ValueError):
            compare(damaged, "eight peaks", text)


def test_seventeen_checks_every_final_load():
    from research.uncomputation.tree_clock_tools.check_seventeen import compare

    report = """height 1 cells 6 cards 6 arcs 10
height 2 cells 42 cards 36 arcs 108
height 3 cells 1332 cards 365 arcs 1654
height 4 cells 119880 cards 13437 arcs 108036
height 5 cells 106952355 cards 2129295 arcs 27431962
retained offers 298380660
load 1 659
load 2 597
load 3 541
load 4 491
load 5 483
load 6 483
load 7 483
load 8 483
checked cards, offers and conflicts
lower 483"""
    assert compare("chained", report) == 483
    for bad in [report.replace("load 8 483", "load 8 481"),
                report.replace("298380660", "298380661"),
                report.replace("checked cards, offers and conflicts\n", "")]:
        with pytest.raises(ValueError):
            compare("chained", bad)
    with pytest.raises(ValueError):
        compare(9, report)
