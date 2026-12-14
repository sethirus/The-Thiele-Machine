"""Count the alarm events independently and compare the corresponding logical votes."""
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, log, prod


def majority(width, p):
    """Enumerate all physical flip histories of one block."""
    return sum(prod(p if b else 1-p for b in history)
               for history in product([False, True], repeat=width)
               if sum(history) * 2 > width)


def test_same_width_and_duration_but_different_return_tests():
    width, days = 5, 20
    assert days * width == 100
    assert 1 + days * (width - 1) == 81
    assert majority(width, Q(1, 2)) == Q(1, 2)
    bad = majority(width, Q(1, 10))
    assert bad == Q(107, 12500)
    alarms = days * bad
    assert alarms == Q(107, 625)
    # One bad vote swaps the two logical signs. Independent rounds make the
    # Bell test pass precisely on histories with an even number of swaps.
    clean = sum(comb(days, j)*bad**j*(1-bad)**(days-j) for j in range(0, days+1, 2))
    assert 1 - alarms >= Q(4, 5)
    assert clean > 1 - alarms
    assert Q(85398, 100000) < clean < Q(85399, 100000)
    # At the tighter target the very same pair succeeds, but this schedule
    # no longer meets the corresponding total false-alarm requirement.
    assert 1 - alarms < Q(84, 100) < clean


def test_unequal_cards_and_free_padding():
    p = Q(1, 10)
    # A fair suffix, absent from the test, doubles the number of possible
    # starts per extra digit. Its contribution to the shortage is zero.
    errors = Q(0)
    shortage = 0.0
    widths = [3, 5, 7, 3, 5, 3, 7]
    for width, padding in enumerate(widths, 1):
        initial = Q(1, 2**padding)
        charge = log(2**(width+padding)) + log(float(initial))
        assert abs(charge - width*log(2)) < 1e-12
        shortage += charge
        # Break exactly tied votes with a fresh fair coin.
        def risk(chance):
            return sum(comb(width, j)*chance**j*(1-chance)**(width-j) *
                       (Q(1, 2) if 2*j == width else int(2*j > width))
                       for j in range(width+1))
        assert risk(Q(1, 2)) == Q(1, 2)
        errors += risk(p)
    assert errors < Q(1, 2)
    t = len(widths)
    s = 1-float(p)
    k = (4*s*s+s-log(1-s))/(1-((1-2*float(p))/s)**2)
    assert errors >= t*exp(-2*k*shortage/t)/4
    assert t*log(t/2) <= 2*k*shortage
