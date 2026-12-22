"""Independent check of the card and slip in the first part of Workings, including the forbidden view."""
from fractions import Fraction as Q
from itertools import product
from math import prod

import numpy as np


def deal(start, p):
    """Enumerate starting cards and fresh tosses forward, keeping the whole joint law."""
    joint = {}
    for initial, weight in enumerate(start):
        for coins in product((0, 1), repeat=3):
            changes = sum(bit << j for j, bit in enumerate(coins))
            joint[initial ^ changes, changes] = weight * prod(p if bit else 1-p for bit in coins)
    assert sum(joint.values()) == 1
    return joint


def test_three_digit_reports():
    uniform = [Q(1, 8)] * 8
    zeros = [1] + [0] * 7
    fair, biased = Q(1, 2), Q(1, 10)
    rare = Q(28, 1000)
    for start, view, expected in ((uniform, 0, fair), (zeros, 0, rare), (uniform, 1, rare)):
        for p, chance in ((fair, fair), (biased, expected)):
            joint = deal(start, p)
            assert sum(w for pair, w in joint.items() if pair[view].bit_count() >= 2) == chance
    # This is the price of using the wrong test. C=0 for the uniform start.
    assert rare < Q(1, 4)
    for p in (fair, biased):
        joint = deal(uniform, p)
        for card in range(8):
            assert sum(joint[card, m] for m in range(8)) == Q(1, 8)
    # The shared-coin variation conserves equality of all three zero digits.
    # With independent fair coins six cards break equality, with one common coin none do.
    assert sum(w for (card, _), w in deal(zeros, fair).items() if card not in (0, 7)) == Q(3, 4)
    shared = {0: 1-biased, 7: biased}
    for j in range(3):
        assert sum(w for m, w in shared.items() if m & (1 << j)) == biased
    assert sum(w for m, w in shared.items() if m not in (0, 7)) == 0


def test_every_sign_move_and_return_with_nonuniform_prior():
    # Build the physical channel using tensor products, without string permutations.
    h = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    basis = np.kron(np.kron(h, h), h)
    start = [Q(k, 30) for k in (0, 4, 7, 9, 0, 2, 3, 5)]
    state = basis @ np.diag(np.array(start, dtype=float)) @ basis.T
    for p in (Q(1, 10), Q(1, 2)):
        joint = deal(start, p)
        for mask in range(8):
            action = np.array([[1]])
            for j in (2, 1, 0):
                action = np.kron(action, np.diag([1, -1 if mask & (1 << j) else 1]))
            # Read before averaging. Cancellation between masks could hide a wrong step.
            mass = sum(joint[i, mask] for i in range(8))
            observed = basis.T @ (action @ state @ action.T) @ basis
            expected = np.diag([float(joint[i, mask] / mass) for i in range(8)])
            np.testing.assert_allclose(observed, expected, atol=1e-14, rtol=0)


def test_swapping_pairs_in_the_wrong_order_changes_the_cost():
    """Here the wash still gains entropy, but it is no longer a projection."""
    def wash(x, left, right):
        y = list(x)
        y[left], y[right] = x[right], x[left]
        return [(a+b)/2 for a, b in zip(x, y)]

    start = [Q(1), Q(0), Q(0)]
    forward = wash(wash(start, 0, 1), 1, 2)
    backward = wash(wash(start, 1, 2), 0, 1)
    assert forward == [Q(1, 2), Q(1, 4), Q(1, 4)]
    assert backward == [Q(1, 2), Q(1, 2), 0]
    assert wash(forward, 0, 1) != forward

    def surprise(p):
        assert p.numerator == 1 and p.denominator.bit_count() == 1
        return p.denominator.bit_length() - 1

    # Relative entropy from the point mass and the entropy rise, both in bits.
    assert surprise(forward[0]) == 1
    assert sum(p * surprise(p) for p in forward) == Q(3, 2)
