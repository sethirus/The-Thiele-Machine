"""Stress the S0 term, the actual washed comparisons and the service schedule."""
import numpy as np
import pytest


def entropy(rho):
    values = np.linalg.eigvalsh(rho)
    assert values.min() >= -1e-13
    assert values.sum() == pytest.approx(1)
    values = values[values > 0]
    return -values @ np.log2(values)


@pytest.mark.parametrize("p", [.01, .27, .5, .84, .99])
def test_decoded_comparison(p):
    # Three-dimensional reference. Two exposed wires. Trace the second
    # wire out at the decoder. Mix two controls before each of four ticks.
    rng = np.random.default_rng(21091)
    x = rng.normal(size=(12, 5)) + 1j*rng.normal(size=(12, 5))
    rho = x @ x.conj().T
    rho /= rho.trace()
    room = 2 + np.log2(3) - entropy(rho)
    assert 0 < room < 2
    distances = np.array([[int(i ^ j).bit_count() for j in range(4)] for i in range(4)])
    wash = np.tile(distances == 0, (3, 3))
    noise = np.tile((1-2*p)**distances, (3, 3))
    a = (1-2*p)**2
    comparisons = []
    for _ in range(4):
        raw = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
        u = np.kron(np.eye(3), np.linalg.qr(raw)[0])

        def tick(state):
            return (.3*state + .7*u @ state @ u.conj().T)*noise

        comparisons = [tick(sigma) for sigma in comparisons]
        before = entropy(rho)
        rho = tick(rho)
        comparisons.append(wash*rho)
        after = entropy(rho)
        assert (1-a)*(entropy(comparisons[-1])-after) <= a*(after-before) + 1e-12

    def decode(state):
        return state.reshape(6, 2, 6, 2).trace(axis1=1, axis2=3)

    ds = []
    for comparison in comparisons:
        sigma = decode(comparison)
        # A negative partial transpose would refute separability.
        pt = sigma.reshape(3, 2, 3, 2).transpose(0, 3, 2, 1).reshape(6, 6)
        assert np.linalg.eigvalsh(pt).min() >= -1e-13
        ds.append(abs(np.linalg.eigvalsh(decode(rho)-sigma)).sum())
    assert min(ds) <= np.sqrt(2*np.log(2)*a*room/((1-a)*len(ds))) + 1e-12
    if p == .5:
        assert max(ds) == pytest.approx(0, abs=1e-13)


@pytest.mark.parametrize("p", [.01, .25, .75, .99])
def test_scheduled_service(p):
    # A mixed Bell input and a maximally mixed disposable bit.
    # Replacing the latter by a zero drops entropy by exactly one bit.
    v = np.array([1, 0, 0, 1])/np.sqrt(2)
    pair = .99*np.outer(v, v) + .01*np.eye(4)/4
    before = np.kron(pair, np.eye(2)/2)
    room = 3 - entropy(before)
    assert entropy(before)-entropy(pair) == pytest.approx(1)
    a = (1-2*p)**2
    for t in (2, 4, 6):
        result = pair.copy()
        result[0, 3] = result[3, 0] = pair[0, 3]*(1-2*p)**t
        f = v @ result @ v
        h = entropy(np.diag([f, 1-f]))
        assert f > .5
        assert (1-a)*(1-h)*t/a-room <= 1
