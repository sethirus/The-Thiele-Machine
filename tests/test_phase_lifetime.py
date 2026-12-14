"""Direct stress cases for the draft of 91d, independent of the formal arithmetic."""
import numpy as np
import pytest

TOL = 3e-8


def positive(x):
    assert np.allclose(x, x.conj().T, atol=TOL)
    assert np.linalg.eigvalsh(x).min() >= -TOL


def state(rng, n, rank):
    m = rng.normal(size=(n, rank)) + 1j*rng.normal(size=(n, rank))
    a = m@m.conj().T
    return a/a.trace()


def spectral(f, a):
    d, u = np.linalg.eigh(a)
    return (u*f(d))@u.conj().T


def logm(a):
    return spectral(lambda d: np.log(np.maximum(d, 1e-15)), a)


def tr(a, b):
    z = np.trace(a@b)
    assert abs(z.imag) < TOL
    return z.real


def rel(a, b):
    return tr(a, logm(a)-logm(b))


def mirror(a, u, z):
    return ((1+z)*a+(1-z)*u@a@u)/2


def loss_constants(d):
    s = (1+d)/2
    g = 1-(d/s)**2
    b = s-np.log1p(-s)
    return s, g, b, (4*s*s+b)/g


@pytest.mark.parametrize("d", [0., .1, .5, .9, .999])
def test_one_mirror_different_inputs_and_rank_imbalance(d):
    rng = np.random.default_rng(128)
    s, g, b, k = loss_constants(d)
    for n in (2, 5, 11):
        for j in range(12):
            q, _ = np.linalg.qr(state(rng, n, n))
            u = np.eye(n)-2*q[:, :1]@q[:, :1].conj().T
            a = state(rng, n, 1+j%n)
            B = state(rng, n, 1+j%n)*.999 + np.eye(n)*(.001/n)
            if j == 0:
                a = B
            r, m = mirror(a, u, 0), mirror(B, u, 0)
            c = rel(a, r)
            # The derivative of log in the eigenbasis, evaluated by divided differences.
            l, v = np.linalg.eigh(m)
            gap = l[:, None]-l[None, :]
            div = np.divide(np.log(l[:, None])-np.log(l[None, :]), gap,
                            out=2/(l[:, None]+l[None, :]), where=abs(gap) > 1e-11)
            L = v@(div*(v.conj().T@(B-m)@v))@v.conj().T

            def bend(z):
                return logm(m)+z*L-logm(mirror(B, u, z))

            H = bend(s)
            positive(H)
            positive(b*np.eye(n)-H)
            f = tr(r, H)
            assert tr(r, bend(d)) <= (1-g)*f+TOL
            assert s*s*tr(a, L) <= 4*s*s/g*c+g/2*f+TOL
            assert tr(mirror(a, u, s), H) >= (1-g/2)*f-b/g*c-TOL
            assert rel(r, mirror(B, u, d)) <= rel(a, B)+k*c+TOL


def phase_layer(a, d):
    # Direct matrix entries. The safe or sign labels occupy the leading blocks.
    size = len(a)//2
    weights = np.array([[d**(i^j).bit_count() for i in range(size)] for j in range(size)])
    return a*np.tile(weights, (2, 2))


@pytest.mark.parametrize("n", [1, 2, 3, 4])
@pytest.mark.parametrize("p", [.01, .25, .48])
def test_retained_weights_and_loss_without_common_basis(n, p):
    rng = np.random.default_rng(1973+n)
    d, size = 1-2*p, 2**n
    k = loss_constants(d)[-1]
    noncommuting = 0
    for rank in (1, 2, size, 2*size):
        rho = state(rng, 2*size, rank)
        W = np.kron(np.eye(2), rho[:size, :size]+rho[size:, size:])
        inv = spectral(lambda t: 1/np.where(t > 1e-12, t, np.inf), W)
        x = rho.reshape(2, size, 2, size).transpose(2, 1, 0, 3).reshape(rho.shape)
        y = phase_layer(x, d)
        noncommuting += np.linalg.norm(y@x-x@y) > 1e-6
        positive(W-x@inv@x)
        m = -np.minimum(np.linalg.eigvalsh(x), 0).sum()
        if m < 1e-7:
            continue
        P = spectral(lambda t: (t < 0).astype(float), y)
        eye = np.eye(len(x))
        loss = m+tr(P, y)
        a = 4/m
        total = washed = noisy = cost = reverse = raw = discarded = 0
        for sign, test in ((1, P), (-1, eye-P)):
            root = spectral(lambda t: np.sqrt(np.maximum(sign*t, 0)), x)
            part = root@root
            raw += tr(test, phase_layer(part, d))
            J = root@np.linalg.solve(eye+root@inv@root/a, root)
            positive(J)
            positive(a*W-J)
            positive(part-J)
            positive(part@inv@part/a-part+J)
            discarded += (part-J).trace().real
            total += J.trace().real
            washed += tr(test, phase_layer(J, 0))
            noisy += tr(test, phase_layer(J, d))
            cost += rel(J, phase_layer(J, 0))
            reverse += rel(phase_layer(J, 0), phase_layer(J, d))
        assert abs(loss-raw) < TOL
        assert discarded <= 2/a+TOL
        assert washed >= m/2-TOL
        assert 0 < noisy <= loss+TOL
        assert cost <= 4*a*(rel(rho, phase_layer(rho, 0))+np.log(2))+TOL
        assert washed*np.log(total/noisy)-total*np.log(2) <= reverse+TOL
        assert reverse <= k*cost+TOL
    assert noncommuting == 4


def test_majority_on_identical_washed_laws():
    from fractions import Fraction
    from math import comb

    p = Fraction(1, 10)
    for n in range(1, 26, 2):
        majority = range(n//2+1, n+1)
        fair = sum(Fraction(comb(n, i), 2**n) for i in majority)
        noisy = sum(comb(n, i)*p**i*(1-p)**(n-i) for i in majority)
        assert fair == Fraction(1, 2)
        assert 0 < noisy < fair
        assert noisy**2 <= (4*p*(1-p))**n
        assert -.5*np.log(float(noisy))-np.log(2) <= loss_constants(.8)[-1]*n*np.log(2)


def test_common_flip_defeats_the_washed_sign_test():
    # Safe plus two wires, with an encoded Bell state on 000 and 111.
    ket = np.eye(8)[0]+np.eye(8)[7]
    rho = np.outer(ket, ket)/2
    x = rho.reshape(2, 4, 2, 4).transpose(2, 1, 0, 3).reshape(8, 8)
    z = np.diag([1, -1])
    both = np.kron(np.eye(2), np.kron(z, z))
    for d in (0, .5):
        assert np.array_equal(mirror(x, both, d), x)
        assert np.linalg.eigvalsh(mirror(x, both, d))[0] == -.5
        assert np.linalg.eigvalsh(phase_layer(x, d))[0] == -d**2/2
