"""Independent matrix and arithmetic checks for the common suffix."""
from fractions import Fraction
import math

import numpy as np
import pytest

from research.frame import check_read
from tests.test_reservoir_noise import noise


def test_reports_and_import_order():
    seen = set()
    for module in check_read.MODULES:
        assert module not in seen
        here = check_read.check_noise.HERE
        for line in (here / f"{module}.lean").read_text().splitlines():
            if line.startswith("import ") and (here / f"{line.split()[1]}.lean").exists():
                assert line.split()[1] in seen
        seen.add(module)
    for module, names in check_read.READ.items():
        lines = [check_read.report(module, name) for name in names]
        check_read.verify(module, "\n".join(lines))
        for bad in (lines[:-1], lines[::-1] if len(lines) > 1 else lines*2, lines+["warning"],
                    [lines[0].replace("propext", "sorryAx"), *lines[1:]]):
            with pytest.raises(ValueError):
                check_read.verify(module, "\n".join(bad))


def test_old_past_and_new_deliveries_in_bits():
    q = Fraction(1, 2)
    theta = 2*q*q/(1+q*q)
    start = 64*theta/(1-theta)+6
    assert start == Fraction(146, 3)
    weights = [q**(2*j)/(1-Fraction(1, 6)-q**(2*j)) for j in range(1, 5)]
    assert 8+64*sum(weights)+start*weights[-1] < 43
    assert 8+64*Fraction(180+42+11+3, 1000)+start*weights[-1] < 24


def random_unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def moment(x, power):
    eigenvalues = np.linalg.eigvalsh(x)
    assert eigenvalues.min() > -1e-11
    return (np.maximum(eigenvalues, 0)**power).sum()


def replace(x, d):
    old = x.reshape(2, 4, 2, 4)
    return np.kron(d, old.trace(axis1=0, axis2=2))


@pytest.mark.parametrize("length", [1, 2, 4, 7])
def test_forward_signs_and_final_test(length):
    rng = np.random.default_rng(801+length)
    q, p = .56, .21
    u = random_unitary(rng, 8)
    x = (u * np.array([4., -3., -1., 0., 0., 0., 0., 0.])) @ u.conj().T
    size = np.trace(x @ x).real/8
    distance = np.abs(np.linalg.eigvalsh(x)).mean()
    cost = 0.
    for age in reversed(range(1, length+1)):
        r = 1-q**(2*age)/(1-p)
        if age == length:
            initial = (1-r)/r
        w = random_unitary(rng, 2)
        bias = [1., .5, .9][age % 3]
        d = (w * [bias, 1-bias]) @ w.conj().T
        factor = moment(d, r)/2**(1-r)
        assert 0 < factor <= 1+1e-10
        if bias == .5:
            assert factor == pytest.approx(1)
        cost -= math.log(factor)/r
        for sg in (-1, 1):
            vals, vecs = np.linalg.eigh(sg*x)
            positive = (vecs * np.maximum(vals, 0.)) @ vecs.conj().T
            assert moment(replace(positive, d), r)+1e-7 >= factor*moment(positive, r)
        v = random_unitary(rng, 8)
        x = noise(v @ replace(x, d) @ v.conj().T, q)
    # Use the starting distance itself as epsilon, the stronger block claim.
    loss = distance-np.abs(np.linalg.eigvalsh(x)).mean()
    extra = math.log(size)-2*math.log(distance/2)
    assert loss >= distance*2**(-1/p)*math.exp(-cost-initial*extra) > 0


@pytest.mark.parametrize("rank", [1, 3, 8])
def test_entropy_from_the_left_including_zero_eigenvalues(rank):
    rng = np.random.default_rng(2026+rank)
    q = .72
    u = random_unitary(rng, 8)
    x = (u[:, :rank] * np.arange(1, rank+1)) @ u[:, :rank].conj().T
    x *= 8/x.trace().real
    replaced = replace(x, np.diag([1., 0.]))
    washed = noise(replaced, q)

    def slope(z):
        values = np.linalg.eigvalsh(z)
        assert values.min() > -1e-12
        nonzero = values[values > 1e-12]
        exact = (nonzero * np.log(nonzero)).sum()/8
        step = 1e-5
        r = 1-step
        estimate = (1-(moment(z, r)/8)**(1/r))/step
        assert estimate == pytest.approx(exact, abs=1e-4)
        return exact

    initial, before, after = map(slope, (x, replaced, washed))
    assert before <= initial+math.log(2)+1e-11
    assert after <= q*q*before+1e-11
