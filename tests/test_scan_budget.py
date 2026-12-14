"""Cross-check the recurrence against direct passes on literal input rows."""
from itertools import product
from math import prod

import pytest

from research.frame.scan_budget import solve


def serial(program, passes, row):
    state = 0
    for j in range(passes):
        for column, b in zip(program, row):
            state = column[b][j][state]
    return state


def check(width, passes, n, expected):
    assert solve(width, passes, n, expected - 1) is None
    cost, program = solve(width, passes, n, expected + 1)
    assert len(program) == n and cost == expected
    assert all(len(c) == 2 and all(len(u) == passes for u in c) for c in program)
    assert all(len(t) == width and all(0 <= x < width for x in t)
               for c in program for u in c for t in u)
    assert prod(max(sum(t[q] == y for q in range(width))
                    for y in range(width) for t in (a[j], b[j]))
                for a, b in program for j in range(passes)) == cost
    zero = serial(program, passes, (0,) * n)
    for row in product((0, 1), repeat=n):
        assert (serial(program, passes, row) != zero) == any(row)


@pytest.mark.parametrize("passes,n", [(1, 1), (1, 4), (2, 1), (2, 2), (2, 3)])
def test_two_places(passes, n):
    check(2, passes, n, 2 ** (n - 1))


def test_edges():
    assert solve(1, 1, 1, 100) is None
    assert solve(1, 2, 0, 1) == (1, ())
    assert solve(2, 2, 2, 0) is None
    with pytest.raises(ValueError):
        solve(2, 0, 3, 1)


def test_three_places_one_pass():
    check(3, 1, 3, 2)


def test_three_places_two_passes():
    answer, program = solve(3, 2, 3, 1)
    assert answer == 1
    assert all(sorted(t) == [0, 1, 2] for c in program for packet in c for t in packet)
    zero = serial(program, 2, (0, 0, 0))
    assert all((serial(program, 2, x) != zero) == any(x) for x in product((0, 1), repeat=3))
