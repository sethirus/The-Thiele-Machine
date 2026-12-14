"""Independent finite checks of the one-day comparison and the duration gap."""
from fractions import Fraction as Q
from math import comb

import pytest


def loss(p, n):
    return sum(comb(n, j) * p**j * (1-p)**(n-j) for j in range(1 + n//2, n+1))


@pytest.mark.parametrize("n", range(1, 14))
@pytest.mark.parametrize("p", [Q(1, 7), Q(1, 4), Q(49, 100)])
def test_one_layer_ceiling(n, p):
    # Odd width admits the adjacent likelihood as a rational multiplier.
    # For either parity this threshold splits the upper half from the lower.
    k = n//2
    s = 2**n * p**k * (1-p)**(n-k)
    common = sum(comb(n,j) * min(p**j * (1-p)**(n-j), s / 2**n)
                 for j in range(n+1))
    q = loss(p, n if n%2 else n-1)
    assert s/2 + 1-common == 1-q


@pytest.mark.parametrize("p,allowance", [(Q(1,10), Q(1,10)), (Q(1,4), Q(1,4)),
                                         (Q(1,3), Q(2,5))])
def test_even_duration(p, allowance):
    cases = 0
    for n in range(1, 102, 2):
        q = loss(p, n)
        if q > allowance**2 / 8:
            continue
        days = 2*((allowance + allowance**2/2) // (2*q))
        x = days*q
        reader = allowance // q
        assert reader*q <= allowance < (reader+1)*q
        assert 0 < allowance + allowance**2/4 <= x <= allowance + allowance**2/2 < 1
        assert days >= reader*(1+allowance/4)
        assert (1+(1-x)**2)/2 >= 1-allowance
        cases += 1
    assert cases >= 10


def test_twenty_one_places():
    # Directly count the odd and even totals of bad votes.
    q = loss(Q(1, 4), 21)
    assert q == Q(7061844859, 1099511627776)
    assert 38*q <= Q(1,4) < 39*q
    assert 2*(Q(9,32) // (2*q)) == 42
    even = sum(comb(42, k) * q**k * (1-q)**(42-k) for k in range(0, 43, 2))
    assert Q(79,100) < even == (1+(1-2*q)**42)/2
    assert (42-1)*(21-1) == 820
