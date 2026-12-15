"""Try removing a premise, and check the replay rejects missing evidence."""
from fractions import Fraction
import subprocess

import numpy as np
import pytest

from research.frame import check_chairs


def test_even_columns_and_a_single_leak():
    # Irrational mixing inside each closed class also keeps the even spread.
    t = np.sqrt(2) / 2
    table = np.kron(np.eye(2), [[t, 1-t], [1-t, t]])
    np.testing.assert_allclose(table.sum(axis=0), 1)
    np.testing.assert_allclose(table.sum(axis=1), 1)
    assert not table[2:, :2].any() and not table[:2, 2:].any()
    # Exact arithmetic matters when a leak is smaller than machine precision.
    leak = Fraction(1, 2**100)
    step = ((1-leak, leak), (0, 1))
    assert all(sum(row) == 1 for row in step)
    assert sum(row[1] for row in step) == 1 + leak > 1
    assert float(1 + leak) == 1.0


def test_full_range_and_coherent_inputs():
    # A unitary on YES, with a third direction outside and a relative phase.
    phase = np.exp(1j)
    u = np.array([[0, phase, 0], [1, 0, 0], [0, 0, -1j]])
    np.testing.assert_allclose(u.conj().T @ u, np.eye(3))
    for v in (np.array([1, 0, 0]), np.array([1, 0, 1]) / np.sqrt(2)):
        rho = np.outer(v, v.conj())
        after = u @ rho @ u.conj().T
        np.testing.assert_allclose(u.conj().T @ after @ u, rho, atol=1e-14)
        assert after[2, 2] == pytest.approx(rho[2, 2])
    # Dropping invertibility lets a step map the third direction into YES.
    singular = np.eye(3)
    singular[:, 2] = singular[:, 0]
    assert np.array_equal(singular @ np.array([0, 0, 1]), [1, 0, 0])


def test_refuse_a_changed_or_missing_report():
    lean = "\n".join(f"'Chairs.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                     for name in ("no_entry", "back", "inverse", "support"))
    check_chairs.check_lean(lean)
    for bad in (lean.replace("Quot.sound", "sorryAx"), lean.split("\n", 1)[1]):
        with pytest.raises(ValueError, match="Lean assumptions"):
            check_chairs.check_lean(bad)
    coq = "Closed under the global context\n" * 4 + (
        "Axioms:\nClassicalDedekindReals.sig_forall_dec\nClassicalDedekindReals.sig_not_dec\n"
        "FunctionalExtensionality.functional_extensionality_dep\nClassical_Prop.classic\n")
    check_chairs.check_coq(coq)
    for bad in (coq + "Invented.proof\n", coq.split("\n", 1)[1]):
        with pytest.raises(ValueError, match="Coq assumptions"):
            check_chairs.check_coq(bad)


@pytest.mark.parametrize("stage", [1, 2, 3, 4, 5, 6])
def test_chair_check_stops_at_failure(monkeypatch, stage):
    calls = []

    def stop(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command[0])
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)
        return subprocess.CompletedProcess(command, 0, stdout="")

    monkeypatch.setattr(check_chairs, "check_coq", lambda text: None)
    monkeypatch.setattr(subprocess, "run", stop)
    with pytest.raises(subprocess.CalledProcessError):
        check_chairs.main()
    assert calls == ["coqc", "coqc", "coqc", "coqc", "coqchk", "lake"][:stage]


def test_eighty_yes_places_and_the_missing_promises():
    """Check the printed 81-place table in fractions, including both failure cases."""
    entry, leak = Fraction(4, 5), Fraction(1, 100)
    assert 79 * leak < entry == 80 * leak
    # Index zero is NO. The other eighty places all display YES.
    rows = [[1 - entry] + [leak] * 80]
    for i in range(1, 81):
        row = [leak] + [0] * 80
        row[i] = 1 - leak
        rows.append(row)
    assert all(sum(row) == 1 and min(row) >= 0 for row in rows)
    assert all(sum(column) == 1 for column in zip(*rows, strict=True))
    assert sum(rows[0][1:]) == entry
    assert all(row[0] <= leak for row in rows[1:])

    # Dropping the column promise allows a two-state latch.
    latch = [(1 - entry, entry), (0, 1)]
    assert all(sum(row) == 1 for row in latch)
    assert sum(row[1] for row in latch) == Fraction(9, 5)
    # With unit columns, repeatedly probing YES 1 misses YES 2's leakage.
    biased = [(1 - entry, 0, entry), (0, 1, 0), (entry, 0, 1 - entry)]
    assert all(sum(row) == 1 for row in biased)
    assert all(sum(column) == 1 for column in zip(*biased, strict=True))
    assert biased[1][0] <= leak < biased[2][0]
