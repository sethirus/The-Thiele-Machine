"""Exact arithmetic and adverse test choices for the shared width argument."""
from fractions import Fraction
from math import comb, exp, log, sqrt

import pytest


def test_one_million_ticks():
    ticks = 10**6
    # delta = p = 1/4. At width <= 20, beta^n >= (3/4)^10.
    # The other factor is 3^(-2 sqrt(n)), at least 3^(-9).
    assert 4*20 < 9**2
    assert Fraction(3, 4)**10 / 8 / 3**9 == Fraction(3, 8*4**10)
    assert ticks * Fraction(3, 8*4**10) > Fraction(1, 4)

    # Sum the recurrence from the page and also count each tail by
    # repeatedly appending one flip or one nonflip to a shorter word.
    n = 89
    terms = [3**n]
    for i in range(n):
        term, remainder = divmod(terms[i]*(n-i), 3*(i+1))
        assert not remainder
        terms.append(term)
    rows = [1]
    for _ in range(n):
        rows = [3*a+b for a, b in zip(rows+[0], [0]+rows)]
    assert rows == terms
    assert sum(terms) == 4**n
    loss = sum(terms[45:])
    assert 4*ticks*loss < 4**n
    assert sum(comb(n, i) for i in range(45, n+1))*2 == 2**n


@pytest.mark.parametrize("n", [1, 2, 3, 9, 20, 89])
@pytest.mark.parametrize("p", [0.01, 0.25, 0.49])
def test_least_favorable_rows(n, p):
    # Put as much of the required fair average as possible on
    # high-flip words, including fractions of the last weight class.
    a = -log(2*sqrt(p*(1-p)))
    d = log((1-p)/p)/2
    assert sum(comb(n, i)*(2*i-n)**2 for i in range(n+1)) == n*2**n
    for delta in (Fraction(1, 8), Fraction(1, 4), Fraction(7, 16)):
        owed = delta*2**n
        total = 0
        for k in range(n, -1, -1):
            spent = min(owed, 2*comb(n, k))
            owed -= spent
            prob = p**k*(1-p)**(n-k)
            assert prob*2**n == pytest.approx(exp(-a*n-d*(2*k-n)), abs=0, rel=1e-12)
            total += spent*prob
        assert owed == 0
        assert total >= delta/2*exp(-a*n-d*2*sqrt(n/delta))


def test_correlated_masks_defeat_the_conclusion():
    # A fair pair contains two ones with probability one quarter.
    # Choose just one of the two wires to flip with probability one
    # half in total. Both marginals are 1/4 but 11 never occurs.
    correlated = {(0, 0): Fraction(1, 2), (0, 1): Fraction(1, 4),
                  (1, 0): Fraction(1, 4), (1, 1): 0}
    assert sum(correlated.values()) == 1
    for i in (0, 1):
        assert sum(mass*word[i] for word, mass in correlated.items()) == Fraction(1, 4)
    assert correlated[1, 1] == 0


def test_twenty_one_against_a_simultaneous_wash():
    # With p=delta=1/4 and n=21, a simultaneous wash has probability
    # 2^-21. Even the union bound leaves over half the runs unwashed.
    ticks = 10**6
    assert 2*ticks < 2**21
    # In (6), 2 sqrt(21) < 55/6. Hence tax > 3^(4/3) / 2^24.
    # Cube the comparison with 1/(4T) so no floats enter the decision.
    assert 4*21*6**2 < 55**2
    assert 3**4*ticks**3 > 2**66
