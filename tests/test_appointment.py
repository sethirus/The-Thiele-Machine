"""One outside timing decision and the live wires before a decoder."""
from itertools import permutations

import numpy as np


def wipe_first(word):
    return word & 1


def swap(word):
    return 2*(word & 1) + (word >> 1)


def change(word, early):
    return swap(wipe_first(word)) if early else wipe_first(swap(word))


def test_timing_changes_which_inputs_meet():
    assert [change(w, True) for w in range(3)] == [0, 2, 0]
    assert [change(w, False) for w in range(3)] == [0, 0, 1]
    assert [change(w, w >= 2) for w in range(3)] == [0, 0, 0]
    assert change(3, True) != 0 and change(3, False) != 0


def test_spare_ceiling_includes_coherent_channels():
    # Least significant digit is the spare. First two rows read 00 live.
    # Check all classical permutations and actual mixed-unitary examples.
    assert max(sum(perm[x] < 2 for x in (0, 2, 4)) for perm in permutations(range(8))) == 2
    rng = np.random.default_rng(117)
    for _ in range(12):
        mass = np.zeros(8)
        for weight in (.1, .3, .6):
            u, _ = np.linalg.qr(rng.normal(size=(8, 8)) + 1j*rng.normal(size=(8, 8)))
            mass += weight * (abs(u[:2, :])**2).sum(axis=0)
        np.testing.assert_allclose(mass.sum(), 2, rtol=0, atol=1e-13)
        assert mass[[0, 2, 4]].sum() <= 2+1e-13


def test_an_unrestricted_decoder_would_trivialize_the_task():
    # The constant decoder ignores its input. In particular it does not
    # preserve the uniform distribution on the live wires.
    output = np.zeros((4, 8))
    output[0, :] = 1
    assert output[0, [0, 2, 4]].sum() == 3
    assert not np.allclose(output @ (np.ones(8)/8), np.ones(4)/4)
