"""Boundary cases for the two printed claims. Lean handles the universal quantifiers."""
from fractions import Fraction
from itertools import product

import numpy as np
import pytest


def entropy(table):
    weights = np.linalg.eigvalsh(table)
    assert weights.min() >= -1e-13
    assert weights.sum() == pytest.approx(1)
    positive = weights[weights > 0]
    return -positive @ np.log2(positive)


@pytest.mark.parametrize("rank", [1, 2, 6])
def test_whole_dial_with_a_three_dimensional_reference(rank):
    rng = np.random.default_rng(932 + rank)
    column = rng.normal(size=(6, rank)) + 1j * rng.normal(size=(6, rank))
    rho = column @ column.conj().T
    rho /= rho.trace()
    # The two-by-two block labels belong to the exposed bit.
    # All three directions inside each block must survive the wash.
    sign = np.diag([1] * 3 + [-1] * 3)
    sigma = (rho + sign @ rho @ sign) / 2
    first = entropy(sigma) - entropy(rho)
    assert first > 0
    assert np.linalg.norm(rho @ sigma - sigma @ rho) > 1e-4
    for s in (-1, -0.9, -0.5, 0, 0.5, 0.9, 1):
        p = (1 - s) / 2
        trip = (1 - p) * rho + p * sign @ rho @ sign
        np.testing.assert_allclose(trip, sigma + s * (rho - sigma), atol=1e-14)
        np.testing.assert_allclose((trip + sign @ trip @ sign) / 2, sigma, atol=1e-14)
        loss = entropy(sigma) - entropy(trip)
        assert -1e-12 <= loss <= s**2 * first + 1e-12
        if s in (-1, 0, 1):
            assert loss == pytest.approx(s**2 * first, abs=1e-12)


def test_one_pair_needs_independent_flips():
    # Encode 0 as 00 and 1 as 11. Invert that encoding on the final wire pair.
    # Every flip contributes a minus sign to 11. A Bell pass needs even parity.
    p = Fraction(1, 4)
    wires = ticks = 2
    a = (1 - 2*p)**2

    def overlap(draws, copies):
        total = 0
        for bits in product((0, 1), repeat=draws):
            flips = sum(bits)
            if (copies * flips) % 2 == 0:
                total += p**flips * (1-p)**(draws-flips)
        return total

    independent = overlap(ticks*wires, 1)
    shared = overlap(ticks, wires)
    assert independent == Fraction(17, 32)
    assert shared == 1
    # The entropy of a certain outcome vanishes. Shared flips would contradict
    # the printed ceiling even though each wire has the prescribed marginal.
    assert (1-a)*ticks > a*(wires+1)


def test_fair_flip_with_and_without_a_layer():
    # Bell pair before the first tick and the mixture remaining after it.
    bell = np.outer([1, 0, 0, 1], [1, 0, 0, 1]) / 2
    flip = np.diag([1, -1, 1, -1])
    washed = (bell + flip @ bell @ flip) / 2
    assert np.trace(bell @ bell) == 1
    assert np.trace(bell @ washed) == 0.5
    assert entropy(washed) == 1
