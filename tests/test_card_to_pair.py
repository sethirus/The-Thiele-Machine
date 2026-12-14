"""Exact small alarms, including tie cases and randomized starting cards."""
from fractions import Fraction
from itertools import combinations, product
from math import comb

import pytest


def majority(n, p):
    return sum(comb(n, k)*p**k*(1-p)**(n-k) for k in range(n//2+1, n+1))


def mass(n, p):
    return [p**m.bit_count()*(1-p)**(n-m.bit_count()) for m in range(1 << n)]


@pytest.mark.parametrize("p", [Fraction(1, 9), Fraction(1, 4), Fraction(49, 100)])
@pytest.mark.parametrize("n", range(1, 11))
def test_thumb_attains_sorted_row_minimum(n, p):
    odd = n if n % 2 else n-1
    bits = (1 << odd)-1
    yes = [m for m in range(1 << n) if 2*(m & bits).bit_count() > odd]
    assert len(yes) == 1 << (n-1)
    row = mass(n, p)
    value = sum(row[m] for m in yes)
    assert value == sum(sorted(row)[:len(yes)]) == majority(odd, p)
    if n % 2 == 0:
        # A tie is exactly the group split by ignoring one coordinate.
        ties = [m for m in range(1 << n) if m.bit_count()*2 == n]
        assert 2*len(set(yes) & set(ties)) == len(ties)
        assert len({row[m] for m in ties}) == 1
        assert majority(n, p) < value  # never ringing at a tie fails the detection test


@pytest.mark.parametrize("n", range(1, 5))
def test_all_minimal_half_sets_and_mixed_cards(n):
    p = Fraction(1, 4)
    q = majority(n if n % 2 else n-1, p)
    size = 1 << n
    row = mass(n, p)
    starts = [Fraction(i+1, size*(size+1)//2) for i in range(size)]
    law = [sum(starts[j]*row[i ^ j] for j in range(size)) for i in range(size)]
    assert sum(law) == 1
    assert min(sum(law[i] for i in subset)
               for subset in combinations(range(size), size//2)) >= q
    # Readers may randomize. The cheapest half of the sorted masses
    # gives the same lower bound by exchanging weight in pairs.
    assert sum(sorted(row)[:size//2]) == q


def test_independent_tape_of_ties_and_losses():
    for n, ticks in product(range(1, 11), range(1, 12)):
        odd = n if n % 2 else n-1
        q = majority(odd, Fraction(1, 4))
        even = Fraction(1)
        for _ in range(ticks):
            even = even*(1-q)+(1-even)*q
        assert 1-even <= ticks*q
        assert n + (ticks-1)*(odd-1) >= 1+ticks*(odd-1)
