"""Independent check of the joint-state invariant for fresh bits and wipes."""
import numpy as np
import pytest


def flip(rho, p, bits):
    a = np.arange(len(rho))
    mismatch = (a[:, None] ^ a[None, :]) & ((1 << bits) - 1)
    powers = np.array([x.bit_count() for x in range(1 << bits)])
    return rho * (1-2*p)**powers[mismatch]


def switch(rho, a, b):
    i = np.arange(len(rho))
    move = (((i >> a) ^ (i >> b)) & 1)*((1 << a) + (1 << b))
    return rho[np.ix_(i ^ move, i ^ move)]


def marginal(rho, retired):
    r = 1 << retired
    d = len(rho)//r
    return np.trace(rho.reshape(d, r, d, r), axis1=1, axis2=3)


def wipe(rho, target):
    a = np.arange(len(rho))
    mask = 1 << target
    low = a[a & mask == 0]
    out = np.zeros_like(rho)
    for b in (0, mask):
        out[np.ix_(low, low)] += rho[np.ix_(low+b, low+b)]
    return out


def blank(rho, n):
    v = np.eye(1, 1 << n)
    return np.kron(rho, v.T @ v)


@pytest.mark.parametrize("p", [0, .13, .5, .87, 1])
@pytest.mark.parametrize("safe", [1, 2])
def test_retirement_includes_reference_indices(p, safe):
    # Two live wires. Bring one extra into use and replace two others.
    rng = np.random.default_rng(91)
    n = 2
    v = rng.normal(size=(4 << safe, 3)) + 1j*rng.normal(size=(4 << safe, 3))
    small = v @ v.conj().T
    small /= np.trace(small)
    big = blank(small, 3)
    unused, retired = 3, 0
    for service in ("wipe", "add", "wipe", "none"):
        small = flip(small, p, n)
        big = flip(big, p, 5)
        # Mix two ordinary unitaries. Their joint action is unital
        # and usually has no inverse. Neither touches the reference.
        size = 1 << n
        z = rng.normal(size=(size, size)) + 1j*rng.normal(size=(size, size))
        u = np.kron(np.eye(1 << safe), np.linalg.qr(z)[0])
        wide = np.kron(u, np.eye(1 << (5-n)))
        small = .4*small + .6*u @ small @ u.conj().T
        big = .4*big + .6*wide @ big @ wide.conj().T
        if service == "wipe":
            small = wipe(small, 1)
            big = switch(big, 5-n+1, retired)
            unused -= 1
            retired += 1
        elif service == "add":
            small = blank(small, 1)
            unused -= 1
            n += 1
        assert unused + retired + n == 5
        np.testing.assert_allclose(marginal(big, retired), blank(small, unused),
                                   rtol=0, atol=1e-13)
    assert unused == 0
    np.testing.assert_allclose(marginal(big, retired), small, rtol=0, atol=1e-13)


def test_a_retired_bit_is_not_a_free_blank():
    # Wipe half a Bell pair. The reduced state has lost the original
    # correlation. Reading the old bit again by undoing the swap restores it.
    v = np.array([1, 0, 0, 1])/np.sqrt(2)
    x = np.outer(v, v)
    enlarged = switch(blank(x, 1), 0, 1)
    np.testing.assert_allclose(marginal(enlarged, 1), wipe(x, 0))
    reused = marginal(switch(enlarged, 0, 1), 1)
    np.testing.assert_allclose(reused, x)
    assert abs(reused[0, 3] - wipe(x, 0)[0, 3]) > .49
