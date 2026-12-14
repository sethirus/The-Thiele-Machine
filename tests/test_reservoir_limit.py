"""Boundary tests for the two-budget ceiling. Finite cases cannot certify S3/S4."""
from fractions import Fraction as Q
import math

import numpy as np
import pytest


@pytest.mark.parametrize("q", [Q(1, 1000), Q(1, 2), Q(9, 10), Q(999, 1000)])
def test_exponent_units(q):
    theta = 2*q*q/(1+q*q)
    old = q*(1+q*q)/((1-q)*(1-q*q))
    limiting = q*q/(1-q*q)/(1-theta)
    assert limiting == old*q/(1+q) < old/2
    assert limiting > -math.log2((1-q*q)*(1-q**4))/2
    for p in ((1-q*q)/16, 1-q):
        r = 1-q*q/(1-p)
        assert 0 < r < 1 and q*q == (1-p)*(1-r)
        rate = (1-r)/r/(1-theta)
        assert limiting < rate
        if p == 1-q:
            assert rate == old


def test_finite_exclusion():
    q, eps, k, p = Q(1, 2), Q(1, 4), 64, Q(1, 16)
    theta = 2*q*q/(1+q*q)
    b = q*q/(1-p-q*q)
    # Test the contradiction at a power of two without taking a floating log.
    assert eps == 2**2 * Q(1, 16)
    c = b/(1-theta)
    fixed = 2+1/p+6*b
    assert fixed+c*k == Q(1946, 33)
    assert fixed+c*(k+(theta*k/(1-theta)+4)/2**59) < 59
    assert (1+4*q)/(1-q) + k*q*(1+q*q)/((1-q)*(1-q*q)) > 112


def reset(x, count):
    # Physical normalization, on the first count wires.
    a = 1 << count
    b = len(x)//a
    if a == 1:
        return x
    zero = np.zeros((a, a))
    zero[0, 0] = 1
    return np.kron(zero, np.trace(x.reshape(a, b, a, b), axis1=0, axis2=2))


def noise(x, q):
    # Independent local replacement including the just-delivered qubits.
    z = x.reshape((2,)*6)
    for j in range(3):
        moved = np.moveaxis(z, (j, j+3), (0, 1))
        washed = np.zeros_like(moved)
        washed[0, 0] = washed[1, 1] = (moved[0, 0]+moved[1, 1])/2
        z = np.moveaxis(q*moved+(1-q)*washed, (0, 1), (j, j+3))
    return z.reshape(8, 8)


def amounts(x):
    vals = np.linalg.eigvalsh(x)
    # x is half a physical difference. Scaling by 8 cancels in the 1-norm.
    return abs(vals).sum(), math.log(8*(vals @ vals))


@pytest.mark.parametrize("q", [0.5, 0.9])
@pytest.mark.parametrize("schedule", [(0, 0, 2), (1, 0, 1), (2, 0, 0)])
def test_uneven_suffix(q, schedule):
    rng = np.random.default_rng(712)
    x = np.diag([0.5, -0.5]+[0.0]*6)
    p = (1-q*q)/4
    r = 1-q*q/(1-p)
    theta = 2*q*q/(1+q*q)
    b = (1-r)/r
    records = [amounts(x)]
    for k in schedule:
        u = np.linalg.qr(rng.normal(size=(8, 8))+1j*rng.normal(size=(8, 8)))[0]
        y = u @ reset(x, k) @ u.conj().T
        x = noise(y, q)
        assert np.linalg.norm(x @ y-y @ x) > 1e-10
        records.append(amounts(x))
    eps = records[-1][0]/2
    assert eps > 0
    log_a = math.log(eps)-math.log(2)/p+2*b*math.log(eps/2)
    for i, k in enumerate(schedule):
        d, h = records[i]
        later, end = records[i+1]
        cost = k*math.log(2)
        assert end <= theta*(h+cost)+1e-12
        assert math.log(d-later) >= log_a-b*(h+cost)
        assert (h-end+cost)/(1-theta) >= h+cost-1e-12
    bill = sum(schedule)*math.log(2) + records[0][1] - records[-1][1]
    assert len(schedule)*(log_a+math.log(len(schedule))) <= b*bill/(1-theta)


def test_replacement_can_destroy_the_entire_signal():
    x = np.diag([0.5, -0.5]+[0.0]*6)
    assert not reset(x, 3).any()  # h is undefined here. The suffix has failed.
