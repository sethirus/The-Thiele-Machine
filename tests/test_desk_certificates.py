"""Test the finite hypotheses directly, including adverse choices of row."""
from itertools import product
from math import comb

import pytest

from research.frame.button_room import Desk, example
from research.frame.growth.certificate import cutoff, verify


def test_unlimited_budget_is_a_different_question():
    desk = Desk(3, frozenset(range(3)), ((2, 2, 2),), (2,))
    # C feeds itself, so the least reserve is (1,1,2).
    assert desk.lifetime(1) == 0
    assert desk.lifetime(2) is None
    assert cutoff(desk, 1) == 1
    with pytest.raises(ValueError):
        cutoff(desk, 0)


def test_clearing_denominators_can_break_a_fixed_budget():
    desk = Desk(6, frozenset(range(6)),
                ((3, 3, 3, 0, 1, 2), (4, 4, 4, 0, 1, 2), (5, 1, 2, 5, 5, 0)),
                (2, 2, 2))
    # Divide this feasible reserve by two. Every weight lies in [1,2].
    doubled = (2, 2, 2, 3, 3, 4)
    assert desk.step(doubled) == doubled
    assert desk.lifetime(2) == 1
    assert desk.lifetime(3) == 4
    assert desk.lifetime(4) is None


def test_cutoff_all_two_place_desks():
    for buttons in product(product(range(2), repeat=2), repeat=2):
        for starts in ({0}, {1}, {0, 1}):
            for tickets in product((1, 2), repeat=2):
                desk = Desk(2, frozenset(starts), buttons, tickets)
                for width in range(1, 7):
                    passed = desk.minimum(cutoff(desk, width)) <= width
                    assert passed == (desk.lifetime(width) is None)


@pytest.mark.parametrize("degree", [0, 1, 2, 3, 5, 12])
def test_chain_of_persistent_sums(degree):
    places = range(degree+1)
    buttons = tuple(tuple(x + (x == i) for x in places) for i in range(degree))
    desk = Desk(degree+1, frozenset(places), buttons, (1,)*degree)
    cols = tuple(tuple(int(x >= j) for x in places) for j in places)
    assert verify(desk, cols) == (degree, degree, 1)
    for t, row in enumerate(desk.rows(32)):
        assert row == tuple(sum(comb(t, j) for j in range(x+1)) for x in places)


def test_critical_and_exponential():
    assert verify(example(True, 2), ((2, 2, 1, 1), (0, 0, 1, 1))) == (1, 3, 2)
    desk = Desk(4, frozenset(range(4)),
                ((0, 0, 2, 3), (1, 1, 2, 3), (2,)*4, (3,)*4), (1,)*4)
    assert verify(desk, ((1, 1, 1, 1), (0, 0, 1, 1)), base=2) == (1, 3, 1)


def test_unsound_proposals():
    with pytest.raises(ValueError, match="tight"):
        verify(example(True, 2), ((1, 1, 1, 1), (0, 0, 1, 1)))
    with pytest.raises(ValueError, match="Uncovered"):
        verify(example(True, 2), ((1, 1, 1, 1),))
    with pytest.raises(ValueError, match="highest"):
        verify(example(False, 3), ((1,)*4, (0,)*4))
    desk = Desk(3, frozenset({2}), ((0, 0, 2), (1, 1, 2)), (1, 1))
    with pytest.raises(ValueError, match="Unreachable"):
        verify(desk, ((1, 1, 1),))
    assert verify(desk, ((0, 0, 1),)) == (0, 2, 1)


@pytest.mark.parametrize("m", [2, 3, 4, 5, 6, 7, 8, 20, 60])
def test_exponential_reserve(m):
    from research.frame.growth.reserve import family, least
    desk, row = family(m), least(m)
    assert desk.step(row) == row
    assert max(row) == (5*2**m + (-1)**m)//3
    assert max(row) <= 3 * min(row)
    for i, button in enumerate(desk.buttons):
        assert button[-1] == button[i] == desk.n-1
        assert sum(row[x] for x, y in enumerate(button) if y == i) == 2*row[i]
    if m <= 8:
        # Iterate from the actual start independently of the closed form.
        prev = desk.initial
        for _ in range(cutoff(desk, max(row))):
            new = desk.step(prev)
            if new == prev:
                break
            prev = new
        assert prev == row == new
