"""Independent checks of the preparation and its exact price in ledger row 91m."""
from fractions import Fraction as Q
import math

import numpy as np
import pytest

from research.frame import check_mixed


def log_score(values, v):
    assert np.min(values) > 0
    return (np.logaddexp.reduce(v*np.log(values))-math.log(len(values)))/v


def loss_limit(weights, v):
    s = 1-1/v
    return (s-1)*math.log(len(weights))-s*math.log(sum(weights**(1/s)))


def rotated(values, rng):
    dim = len(values)
    u = np.linalg.qr(rng.normal(size=(dim, dim))+1j*rng.normal(size=(dim, dim)))[0]
    return (u*values) @ u.conj().T


@pytest.mark.parametrize("m,n", [(1, 3), (2, 1), (2, 3), (3, 2), (4, 5)])
@pytest.mark.parametrize("v", [-0.125, -1, -3.5, -65])
def test_matrix_pullback(m, n, v):
    rng = np.random.default_rng(600*m+n)
    for rank in range(1, m+1):
        w = np.zeros(m)
        w[:rank] = rng.random(rank)
        w /= w.sum()
        D = rotated(w, rng)
        x = rng.uniform(.02, 1, m*n)
        E = rotated(x, rng)
        # Compute the test by contracting the original matrices in a fixed
        # basis. No diagonal assumption or preselected retained eigenbasis.
        pulled = np.einsum("ba,aibj->ij", D, E.reshape(m, n, m, n))
        H = rotated(rng.dirichlet(np.ones(n)), rng)
        assert np.trace(H @ pulled) == pytest.approx(np.trace(np.kron(D, H) @ E))
        y = np.linalg.eigvalsh(pulled)
        assert log_score(x, v)-log_score(y, v) <= loss_limit(w, v)+2e-12


@pytest.mark.parametrize("v", [-.25, -1, -2, -10])
def test_sharp_after_scaling_and_with_unused_settings(v):
    for w in map(np.array, [[.9, .1], [.5, .5], [.7, .2, .1], [1., 0.], [.3, 0., .7]]):
        live = w > 0
        errors = []
        for t in (.1, .001, 1e-7):
            lamp = np.full(len(w), t**(1/v))
            lamp[live] = w[live]**(1/(1-1/v)-1)
            lamp /= max(lamp)
            gap = log_score(lamp, v)-math.log(w @ lamp)
            errors.append(loss_limit(w, v)-gap)
        if live.all():
            assert max(map(abs, errors)) < 1e-12
        else:
            assert 0 < errors[2] < errors[1] < errors[0]
            assert errors[2] < 1e-6


def test_coin_and_independence():
    x = Q(1, 3)
    old = 2/(1/x + 1)
    assert (Q(9, 10)*x+Q(1, 10))/old == Q(4, 5)
    # When the fresh and retained coins are correlated, a fair marginal
    # alone gives no zero-loss guarantee. Accept equal faces rarely.
    eps = Q(1, 20)
    both = 4/(2/eps + 2)
    assert eps < both
    assert (eps+1)/2 >= both


def test_four_ages_with_biased_independent_deliveries():
    # Outward rational bounds for the conditional calculation in backwards_read.md.
    # Roots and log comparisons use integers alone.
    certificate = [
        (7, 928901, 199526, 33476, 180),
        (37, 907140, 118850, 27907, 42),
        (157, 901779, 104411, 26841, 11),
        (637, 900444, 101085, 26586, 3),
    ]
    total = Q()
    for age, (d, x, y, b, u) in enumerate(certificate, start=1):
        assert Q(3, d) == 1/(Q(5, 6)*4**age-1)
        assert Q(x, 10**6)**(d+3) < Q(9, 10)**d
        assert Q(y, 10**6)**(d+3) < Q(1, 10)**d
        assert Q(b, 10**4) < Q(x+y, 10**6)**(d+3)
        assert Q(b, 10**4)**1000 > 2**(3000-u*d)
        total += Q(u, 1000)
    assert 8+64*total+138*Q(3, 637) < 24


def test_mixed_reports_must_be_complete_and_free_of_placeholders():
    for module, names in check_mixed.REPORTS.items():
        lines = [f"'{module}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                 for n in names]
        check_mixed.verify(module, "\n".join(lines))
        for bad in (lines[1:], lines[::-1], lines[:-1]+["sorryAx"]):
            with pytest.raises(ValueError):
                check_mixed.verify(module, "\n".join(bad))
