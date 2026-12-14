"""Boundary checks for the phase-orbit draft. No finite test proves its asymptotics."""
from fractions import Fraction as Q
from itertools import product
from math import log

import numpy as np
import pytest


def test_binary_joint_law_at_and_across_the_cut():
    for p in (Q(1, 100), Q(1, 4), Q(49, 100)):
        for a, b in product([Q(-1, 2), -p, -p/2, 0, p/2, p, Q(1, 2)], repeat=2):
            base = [(p if i != j else 1-p)/2 for i, j in product(range(2), repeat=2)]
            law = []
            for i, j in product(range(2), repeat=2):
                x, y = (2*i-1)*a, (2*j-1)*b
                law.append(base[2*i+j] + (x+y)*Q(1, 2) if abs(a)+abs(b) <= p
                           else (Q(1, 2)+x)*(Q(1, 2)+y))
            assert min(law) >= 0 and sum(law) == 1
            assert sum(law[2:]) == Q(1, 2)+a and sum(law[1::2]) == Q(1, 2)+b
            cost = sum(v*log(v/u) for v, u in zip(law, base) if v)
            assert cost <= log(2/p)/p**2*2*(a*a+b*b) + 1e-14


def transpose_reference(rho):
    d = len(rho)//2
    return rho.reshape(2, d, 2, d).transpose(2, 1, 0, 3).reshape(rho.shape)


def negative_mass(x):
    return -np.minimum(np.linalg.eigvalsh(x), 0).sum()


def shifted(x, mask):
    idx = np.arange(len(x)) ^ mask
    return x[np.ix_(idx, idx)]


@pytest.mark.parametrize("n", [1, 3, 5])
@pytest.mark.parametrize("p", [0.01, 0.25, 0.49])
def test_repetition_block_in_real_x_basis(n, p):
    d = 2**n
    pair = np.zeros(2*d)
    pair[[0, -1]] = 1/np.sqrt(2)
    original = np.outer(pair, pair)
    rho = .87*original + .13*shifted(original, d-1)
    x = transpose_reference(rho)
    assert negative_mass(x) == pytest.approx(.37)
    weights = [p**m.bit_count()*(1-p)**(n-m.bit_count()) for m in range(d)]
    for mask in range(d):
        other = shifted(x, mask)
        # Commuting with each translate implies pairwise commutation by translation.
        np.testing.assert_allclose(x@other, other@x, atol=1e-13)
    after = sum(w*shifted(rho, i) for i, w in enumerate(weights))
    loss = negative_mass(x) - negative_mass(transpose_reference(after))
    error = sum(w for i, w in enumerate(weights) if 2*i.bit_count() > n)
    assert loss == pytest.approx(.74*error)
    assert error <= (2*np.sqrt(p*(1-p)))**n
    assert negative_mass(sum(shifted(x, i) for i in range(d))/d) < 1e-12


def test_general_code_need_not_commute():
    # A maximally entangled pair with its second local basis tilted inside two qubits.
    v = np.zeros(8)
    v[0], v[5], v[6] = 1/np.sqrt(2), .5, .5
    rho = np.outer(v, v)
    x = transpose_reference(rho)
    other = shifted(x, 1)
    assert negative_mass(x) == pytest.approx(.5)
    assert (x@other)[0, 5] == pytest.approx(1/(4*np.sqrt(2)))
    assert (other@x)[0, 5] == pytest.approx(1/(8*np.sqrt(2)))
    assert np.linalg.norm(x@other-other@x) > .1


def test_signed_measure_domination_including_rank_deficiency():
    rng = np.random.default_rng(1412)
    for d, rank in product((2, 4, 8), (1, 2, 5)):
        z = rng.normal(size=(2*d, rank)) + 1j*rng.normal(size=(2*d, rank))
        rho = z@z.conj().T
        rho /= np.trace(rho)
        x = transpose_reference(rho)
        twice_b = np.kron(np.eye(2), rho[:d, :d]+rho[d:, d:])
        y = np.kron(np.array([[0, -1j], [1j, 0]]), np.eye(d))
        np.testing.assert_allclose(x, twice_b-y@rho@y, atol=1e-13)
        for sign in (-1, 1):
            assert np.linalg.eigvalsh(twice_b+sign*x).min() >= -1e-13
