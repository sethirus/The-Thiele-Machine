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


@pytest.mark.parametrize("n,t,p", [(1, 3, Q(1, 4)), (3, 2, Q(1, 3)),
                                    (3, 3, Q(1, 4)), (5, 2, Q(1, 5))])
def test_fixed_other_rounds_certificate(n, t, p):
    """Check the whole linear upper certificate, not only the voting code."""
    from itertools import product

    masks = range(2**n)
    weights = [p**i.bit_count() * (1-p)**(n-i.bit_count()) for i in masks]
    bad = [i.bit_count() > n//2 for i in masks]
    price = max(w for w, error in zip(weights, bad) if error)
    # A fair round constrains the unweighted sum of scores along its line.
    # Each selected line changes one mask while every other mask stays fixed.
    charges = {}
    allowance = 0
    for j in range(t):
        for rest in product(masks, repeat=t-1):
            if any(bad[m] for m in rest[:j]) or sum(bad[m] for m in rest[j:]) % 2:
                continue
            multiplier = price
            for m in rest:
                multiplier *= weights[m]
            allowance += multiplier * len(masks)/2
            for m in masks:
                page = rest[:j] + (m,) + rest[j:]
                charges[page] = charges.get(page, 0) + multiplier

    even = 0
    for page in product(masks, repeat=t):
        prob = Q(1)
        for m in page:
            prob *= weights[m]
        charged = charges.get(page, 0)
        # Each score is in [0,1]. Only positive residuals can raise the upper bound.
        allowance += max(0, prob-charged)
        if sum(bad[m] for m in page) % 2:
            assert prob <= charged
        else:
            assert charged <= prob
            even += prob
    assert allowance == even == (1+(1-2*loss(p, n))**t)/2


def test_two_photographs_and_limit_of_charging():
    q = loss(Q(1, 4), 3)
    assert (1-q)**2 + q**2 == Q(377, 512) < Q(3, 4)
    assert (1+(1-2*q)**3)/2 == Q(5427, 8192)
    # The all-good page using the least likely good row each day.
    # This is a failure of the certificate, not of the voting code.
    p = Q(1, 4)
    light_good, heavy_bad = p*(1-p)**2, p**2*(1-p)
    assert 3*heavy_bad == light_good < 4*heavy_bad
