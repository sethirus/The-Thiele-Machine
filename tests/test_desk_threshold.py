"""Certify both answers, including equality, without a floating-point tolerance."""
from fractions import Fraction

import pytest

from research.frame.button_room import Desk, example
from research.frame.growth.threshold import check, solve


@pytest.mark.parametrize("second,k,rate", [
    (False, 1, 1), (False, 2, 1), (True, 1, 2), (True, 2, 1),
])
def test_button_desks(second, k, rate):
    d = example(second, k)
    for base in (Fraction(3, 2), 2, 2 + Fraction(1, 10**24)):
        answer = solve(d, base)
        assert check(d, base, answer) == (rate < base)
        with pytest.raises(ValueError):
            check(d, base, (answer[0], (0,)*len(answer[1])))


def test_unequal_tickets_and_late_start():
    # A row reads A+B and B reads (A+B)/2. The growth base is 3/2.
    buttons = ((0, 0, 2), (1, 1, 2))
    for start, rate in [(0, Fraction(3, 2)), (1, Fraction(3, 2)), (2, 1)]:
        d = Desk(3, frozenset({start}), buttons, (1, 2))
        for base in (Fraction(149, 100), Fraction(3, 2), Fraction(151, 100)):
            assert check(d, base, solve(d, base)) == (rate < base)


def test_irrational_boundary_and_no_buttons():
    # The first two maximizing rows give the Fibonacci matrix.
    d = Desk(3, frozenset({0}), ((0, 0, 2), (1, 2, 2)), (1, 1))
    for base in (Fraction(55, 34), Fraction(89, 55)):
        assert check(d, base, solve(d, base)) == (base**2 > base + 1)
    blank = Desk(2, frozenset({1}), (), ())
    assert check(blank, 2, solve(blank, 2))
    for base in (1, 0, 1.5, True):
        with pytest.raises(ValueError):
            solve(blank, base)
    with pytest.raises(ValueError):
        check(blank, 2, (True, (1.0, 2.0)))
