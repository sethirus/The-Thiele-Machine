"""Claims 92e–h. Independent finite checks accompany the universal proofs."""
from fractions import Fraction
from itertools import product
from math import log2

import numpy as np
import pytest

from research.frame.button_room import Desk, example
from research.frame.desk_limits import reserve, ticket_count, uniform, worst_hat


def _check_isometry(matrix):
    np.testing.assert_allclose(matrix.conj().T @ matrix, np.eye(matrix.shape[1]), atol=1e-12)


def test_quantum_lift_and_fresh_tickets():
    # Change basis on the wheel and on the discarded tickets. In the changed
    # coordinates no classical slot label is supplied to the next press.
    d = Desk(3, frozenset({0, 2}), ((0, 0, 0), (1, 1, 2)), (2, 1))
    horizon = 4
    width, tables = d.wire(horizon)
    size = width*d.n
    basis = np.kron(np.eye(d.n), np.fft.fft(np.eye(width), norm="ortho"))
    operators = []
    for k, table in zip(d.tickets, tables):
        rows = np.zeros((k*size, size), complex)
        for (s, j), (y, w, ticket) in table.items():
            rows[ticket*size + y*width+w, s*width+j] = 1
        out = np.kron(np.fft.fft(np.eye(k), norm="ortho"), basis)
        matrix = out @ rows @ basis.conj().T
        _check_isometry(matrix)
        broken = matrix.copy()
        broken[:, 1] = broken[:, 0]
        with pytest.raises(AssertionError):
            _check_isometry(broken)
        operators.append(matrix.reshape(k, size, size))

    runs = [(s, basis[:, [s*width]]) for s in d.starts]
    for _ in range(horizon):
        new = []
        for s, columns in runs:
            for button, blocks in zip(d.buttons, operators):
                # Keep old ticket histories as separate columns. The new
                # memory's reduced density matrix is the sum of outer products.
                v = np.hstack([block @ columns for block in blocks])
                probability = np.diag(v @ v.conj().T).reshape(d.n, width).sum(axis=1)
                np.testing.assert_allclose(probability, np.eye(d.n)[button[s]], atol=1e-12)
                new.append((button[s], v))
        runs = new


def test_mixed_support_adds_dimensions():
    # Two ticket components in the same inside label have rank two.
    v = np.array([[1, 1], [1j, -1j]]) / 2
    assert np.linalg.matrix_rank(v @ v.conj().T) == 2
    np.testing.assert_allclose(v @ v.conj().T, np.eye(2)/2)
    assert np.linalg.matrix_rank(np.hstack([v, v])) == 2


def test_unreachable_wires_and_unknown_age():
    close = Desk(2, frozenset({0}), ((1, 1),), (1,))
    assert ticket_count(close, 1, 1) == 1
    k, tables, hat = worst_hat(close, 2, 1)
    assert k == 2
    assert {len(word) for _, word in hat.preparations.values()} == {0, 1}
    assert {tables[0][p][:2] for p in hat.preparations} == {(1, 0)}
    assert worst_hat(close, 0, 3)[2] is None
    assert worst_hat(Desk(2, frozenset({1}), (), ()), 5, 1)[2] is None
    with pytest.raises(ValueError):
        ticket_count(close, 1, 0)


def test_hat_matches_minimum_and_replays():
    for d, deadline, width in [(example(False, 1), 10, 21), (example(True, 1), 10, 21),
                               (example(True, 2), 10, 1), (example(True, 2), 3, 19)]:
        k, tables, hat = worst_hat(d, deadline, width)
        assert len(hat.preparations) == k
        assert uniform(d, k).minimum(deadline) <= width
        assert k == 1 or uniform(d, k-1).minimum(deadline) > width
        for table in tables:
            assert len(set(table.values())) == len(table) == width*d.n
        for old, (s, word) in hat.preparations.items():
            assert s in d.starts and len(word) < deadline
            z = (s, 0)
            for a in word:
                z = tables[a][z][:2]
            assert z == old
            assert tables[hat.button][z][:2] == hat.output
        p = 1/k
        assert sum(-p*log2(p) for _ in hat.preparations) == pytest.approx(log2(k))


def test_worst_loss_by_enumerating_untagged_wirings():
    # Enumerate full maps including unpromised wires. Evaluate only the
    # actually reachable inputs of each possible press, with ages mixed.
    for button, starts, t, w in product(product(range(2), repeat=2),
                                        ((0,), (1,), (0,1)), range(1,5), (1,2)):
        d = Desk(2, frozenset(starts), (button,), (1,))
        best = 2*w
        for table in product(range(2*w), repeat=2*w):
            seen = set()
            layer = {x*w for x in starts}
            for _ in range(t):
                if any(table[x]//w != button[x//w] for x in layer):
                    break
                seen.update(layer)
                layer = {table[x] for x in layer}
            else:
                outputs = [table[x] for x in seen]
                best = min(best, max(outputs.count(z) for z in outputs))
        assert ticket_count(d, t, w) == best


def test_fractional_and_unreachable_reserves():
    # x0 >= 1, x1 >= x0 / 2. The rational witness fits after scaling.
    d = Desk(2, frozenset({0}), ((1, 0),), (2,))
    assert reserve(d) == (2, 1)
    hidden = Desk(3, frozenset({2}), ((0, 0, 2), (1, 1, 2)), (1, 1))
    assert reserve(hidden) == (0, 0, 1)
    assert reserve(Desk(3, frozenset(range(3)), hidden.buttons, hidden.tickets)) is None


def test_break_even_and_beyond():
    changed = Desk(4, frozenset(range(4)), ((3, 3, 2, 2), (2, 2, 3, 3)), (1, 1))
    assert reserve(uniform(changed, 2)) == (1, 1, 1, 1)
    assert reserve(example(True, 2)) is None
    assert reserve(example(True, 3)) == (1, 1, 1, 1)
    for t in range(20):
        assert changed.minimum(t) == 2**t
        assert uniform(changed, 2).minimum(t) == 1
        assert example(True, 2).minimum(t) == t+1


def test_scaled_heterogeneous_sandwich():
    d = Desk(3, frozenset(range(3)), ((0, 0, 0), (1, 1, 2)), (2, 1))
    for k in (1, 2, 3):
        q = Desk(d.n, d.starts, d.buttons, tuple(i*k for i in d.tickets))
        totals = [Fraction()] * d.n
        for t, (pold, pnew) in enumerate(zip(d.rows(50), q.rows(50))):
            for x, xnew in enumerate(pnew):
                term = Fraction(pold[x], k**t)
                totals[x] += term
                assert term <= xnew <= totals[x]
        assert (reserve(q) is None) == (k == 1)
