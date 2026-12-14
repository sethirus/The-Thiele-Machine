"""Test one fixed channel at a time. No simulations enter the lifetime proof."""
from pathlib import Path

import numpy as np
import pytest

I = np.eye(2)
ZERO, ONE = I
PAIR = I.flatten() / np.sqrt(2)
SIX = (ZERO, ONE, *((ZERO + z * ONE) / np.sqrt(2) for z in (1, -1, 1j, -1j)))


def test_six_projectors_and_phase_flip():
    # A phase flip is invisible to a reader using only the first two states.
    phase = np.diag([1, -1])
    assert all(abs(np.vdot(x, phase @ x)) == 1 for x in SIX[:2])
    assert np.isclose(np.vdot(PAIR, np.kron(I, phase) @ PAIR), 0)
    # Opposite circular polarizations detect the difference between
    # transpose and conjugate transpose in the printed calculation.
    summed = sum(np.kron(np.outer(v.conj(), v), np.outer(v, v.conj())) for v in SIX)
    np.testing.assert_allclose(summed, np.eye(4) + 2*np.outer(PAIR, PAIR), atol=1e-14)


def scores(kraus, v):
    return sum(abs(np.vdot(v, k @ v))**2 for k in kraus)


def check(kraus, states):
    np.testing.assert_allclose(sum(k.conj().T @ k for k in kraus), I, atol=2e-14)
    # Apply the original operators to vectors, without the block proof.
    joint = [np.kron(I, k) for k in kraus]
    b = scores(joint, PAIR)
    a = sum(scores(kraus, v) for v in SIX)/6
    assert 3*a == pytest.approx(1+2*b, abs=2e-14)
    for v in states:
        assert 1-scores(kraus, v) <= 2*(1-b) + 2e-14
    return a, b


def test_score_and_return():
    assert check([I], SIX) == pytest.approx((1, 1))
    read = [np.outer(v, v) for v in SIX[:2]]
    assert check(read, SIX) == pytest.approx((2/3, 1/2))
    assert scores(read, SIX[0]) == 1
    assert scores(read, SIX[2]) == pytest.approx(1/2)
    rng = np.random.default_rng(42190)
    states = rng.normal(size=(25, 2)) + 1j*rng.normal(size=(25, 2))
    states /= np.linalg.norm(states, axis=1, keepdims=True)
    for size in (1, 2, 3, 4):
        for _ in range(12):
            raw = rng.normal(size=(2*size, 2)) + 1j*rng.normal(size=(2*size, 2))
            Q, _ = np.linalg.qr(raw)
            check(np.split(Q, size), states)


def test_change_of_box_is_visible():
    # Each individual channel can replace its input with that test's
    # known answer. They all pass, but none of them returns the pair.
    for v in SIX:
        replace = [np.outer(v, w) for w in (ZERO, ONE)]
        assert scores(replace, v) == pytest.approx(1)
        assert check(replace, SIX) == pytest.approx((1/2, 1/4))
