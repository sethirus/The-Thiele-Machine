"""Boundary checks for the two simultaneous answers in BORROW."""
import itertools
import math

import numpy as np
import pytest

from research.borrowed_room import check_envelope


def test_quantum_list_kept():
    # A whole-code change of basis can hide the division into list sectors.
    # Read the sign and list as a single measurement after that change.
    eye = np.eye(2)
    X = np.array([[0, 1], [1, 0]])
    Z = np.diag([1, -1])
    for words in (2, 4):
        N = 2 * words
        U = np.exp(2j * np.pi * np.outer(np.arange(N), np.arange(N)) / N) / np.sqrt(N)

        def lift(i, a):
            u = U[:, 2*i:2*i+2]
            return u @ a @ u.conj().T

        for j, operator in enumerate((X, Z)):
            effects = {(i, s): lift(i, (eye+s*operator)/2)
                       for i in range(words) for s in (-1, 1)}
            np.testing.assert_allclose(sum(effects.values()), np.eye(N), atol=1e-13)
            for i, a, b in itertools.product(range(words), (-1, 1), (-1, 1)):
                state = lift(i, (eye+(a*X+b*Z)/math.sqrt(2))/2)
                expected = (a, b)[j]
                for (k, sign), effect in effects.items():
                    p = (1 + sign*expected/math.sqrt(2))/2 if k == i else 0
                    assert np.trace(state @ effect) == pytest.approx(p, abs=1e-13)


def test_questions_can_return_different_lists():
    # Both coins survive. Returning the first or the second as the borrowed
    # bit, depending on the question, still costs four wrong returns in eight.
    for question in range(2):
        assert sum(x[question] != x[2] for x in itertools.product((0, 1), repeat=3)) == 4


def test_assumption_gate():
    good = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   for name in ("Envelope.effect", "Envelope.opposite", "Envelope.joint_score",
                                "Envelope.encode", "Envelope.average", "Envelope.time_share"))
    check_envelope.check_lean(good)
    for bad in (good.replace("Quot.sound", "sorryAx"), good.split("\n", 1)[1]):
        with pytest.raises(ValueError):
            check_envelope.check_lean(bad)
