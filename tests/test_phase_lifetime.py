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


def test_simultaneous_regularization_on_unequal_supports():
    # Both inputs vanish on the fifth axis. The mirror swaps axes 2 and 3,
    # so the wash grows the support while still leaving a common kernel.
    rng = np.random.default_rng(916)
    a = np.zeros((5, 5), complex)
    b = np.zeros_like(a)
    a[:3, :3] = state(rng, 3, 1)
    b[:3, :3] = state(rng, 3, 3)
    u = np.eye(5)[[0, 1, 3, 2, 4]]
    assert np.linalg.norm(a@b-b@a) > .01

    def terms(x, y):
        r = mirror(x, u, 0)
        return np.array([rel(x, y), rel(r, mirror(y, u, .7)), rel(x, r)])

    assert np.linalg.matrix_rank(mirror(b, u, .7)) == 4
    limit = terms(a, b)
    assert limit[1] <= limit[0]+loss_constants(.7)[-1]*limit[2]+TOL
    for eps in (1e-4, 1e-7, 1e-10):
        extra = eps*np.eye(5)/5
        actual = terms((1-eps)*a+extra, (1-eps)*b+extra)
        assert np.max(np.abs(actual-limit)) < 10*eps*abs(np.log(eps))


@pytest.mark.parametrize("p", [.01, .13, .39])
def test_pair_through_encoding_changed_controls_and_local_decoder(p):
    rng = np.random.default_rng(91)
    bell = np.array([1, 0, 0, 1])/np.sqrt(2)
    rho = np.outer(bell, bell)

    def transpose_reference(x):
        size = len(x)//2
        return x.reshape(2, size, 2, size).transpose(2, 1, 0, 3).reshape(x.shape)

    def mass(x):
        return -np.minimum(np.linalg.eigvalsh(transpose_reference(x)), 0).sum()

    def unitary():
        return np.linalg.qr(state(rng, 4, 4))[0]

    def local(x, ops):
        lifted = [np.kron(np.eye(2), op) for op in ops]
        return sum(k@x@k.conj().T for k in lifted)

    enc = unitary()
    x = local(rho, [enc[:, :2]])
    assert abs(mass(x)-.5) < TOL
    for _ in range(3):
        xx = transpose_reference(x)
        positive(phase_layer(xx, 0))
        y = phase_layer(x, 1-2*p)
        assert np.allclose(transpose_reference(y), phase_layer(xx, 1-2*p))
        assert mass(y) <= mass(x)+TOL
        v = unitary()
        controls = [np.sqrt(.98)*v, np.sqrt(.02)*unitary()]
        enc = v@enc
        x = local(y, controls)
        assert np.allclose(transpose_reference(x), local(transpose_reference(y), controls))
        assert mass(x) <= mass(y)+TOL
        dec = enc.conj().T
        out = local(x, [dec[:2], dec[2:]])
        assert abs(out.trace()-1) < TOL
        assert mass(out) <= mass(x)+TOL
        f = tr(rho, out)
        assert f <= .5+mass(out)+TOL
        if p == .01:
            assert f > .5


@pytest.mark.parametrize("p", [.01, .2, .49])
def test_two_votes_in_six_wires_without_reset(p):
    # Reference, three active wires, then three waiting wires. Evolve
    # the full density matrix, including idle wires and every old note.
    h = np.array([[1., 1.], [1., -1.]])/np.sqrt(2)
    first = np.kron(h, np.eye(4))
    all_three = np.kron(h, np.kron(h, h))
    # XOR the first index into the two others in the sign basis.
    copy = np.eye(8)[:, [i ^ (3 if i >= 4 else 0) for i in range(8)]]
    encode = all_three@copy@first

    def label(i):
        vote = i.bit_count() >= 2
        minority = i ^ (7 if vote else 0)
        return 4*vote + [0, 1, 2, 4].index(minority)

    decode = first@np.eye(8)[:, [label(i) for i in range(8)]]@all_three
    for matrix in (encode, decode):
        assert np.allclose(matrix.T@matrix, np.eye(8))
    # Fixed six-wire permutation exchanges the first wire in each block.
    swap = np.eye(64)[:, [i ^ (36 if bool(i & 32) != bool(i & 4) else 0)
                          for i in range(64)]]
    bell = (np.eye(4)[0]+np.eye(4)[3])/np.sqrt(2)
    start = np.kron(bell, np.eye(32)[0])
    rho = np.outer(start, start)

    def move(x, gate):
        u = np.kron(np.eye(2), gate)
        return u@x@u.T

    def tick(x, front):
        def here(u):
            return np.kron(u, np.eye(8)) if front else np.kron(np.eye(8), u)
        return move(phase_layer(move(x, here(encode)), 1-2*p), here(decode))

    rho = tick(rho, True)
    # No operation measures or clears a note. Compare the old block's
    # marginal before and after the second layer, including idle noise.
    rho = move(rho, swap)
    old = np.einsum("aijakj->ik", rho.reshape(2, 8, 8, 2, 8, 8))
    rho = tick(rho, False)
    assert np.allclose(np.einsum("aijakj->ik", rho.reshape(2, 8, 8, 2, 8, 8)), old)
    # Ignore the notes only at readout. Two logical flips cancel.
    out = np.einsum("aibjcidj->abcd",
                    rho.reshape(2, 8, 2, 4, 2, 8, 2, 4)).reshape(4, 4)
    bad = 3*p**2*(1-p)+p**3
    fail = 2*bad*(1-bad)
    flipped = np.array([1., 0., 0., -1.])/np.sqrt(2)
    assert np.allclose(out, (1-fail)*np.outer(bell, bell)+fail*np.outer(flipped, flipped))


@pytest.mark.parametrize("size,votes", [(1, 4), (3, 2), (3, 3), (5, 1)])
@pytest.mark.parametrize("p", [0., .03, .27, .5])
def test_reused_voting_wires_with_every_old_note_in_the_box(size, votes, p):
    """Simulate the full box in the ordinary basis, independent of the Lean labels."""
    from math import comb

    notes = 2**(size-1)
    waiting = notes**(votes-1)
    dimension = 2*notes*waiting
    assert dimension == 2**(1+votes*(size-1))

    # Decode by a Hadamard on each voting wire, then a permutation of
    # ordinary strings. The reserve stays in the ordinary basis throughout.
    h = np.array([[1., 1.], [1., -1.]])/np.sqrt(2)
    basis = np.ones((1, 1))
    for _ in range(size):
        basis = np.kron(basis, h)
    minorities = [i for i in range(2*notes) if 2*i.bit_count() < size]
    assert len(minorities) == notes
    unpack = np.kron(basis[minorities + [2*notes-1-i for i in minorities]], np.eye(waiting))
    assert np.allclose(unpack@unpack.T, np.eye(dimension))
    # Prepare one entangled pair. No additional ancillas in this calculation.
    bell = np.array([1., 0., 0., 1.])/np.sqrt(2)
    v = np.kron(bell, np.eye(dimension//2)[0])

    def active(x, u):
        op = np.kron(np.eye(2), u)
        return op@x@op.T

    def read(x):
        return x.reshape(2, 2, -1, 2, 2, dimension//2).trace(axis1=2, axis2=5).reshape(4, 4)

    rho = active(np.outer(v, v), unpack.T)
    q = sum(comb(size, j)*p**j*(1-p)**(size-j) for j in range(size//2+1, size+1))
    for j in range(votes):
        decoded = active(phase_layer(rho, 1-2*p), unpack)
        # The odd-parity formula counts recoveries after several bad votes.
        f = tr(np.outer(bell, bell), read(decoded))
        assert f == pytest.approx((1+(1-2*q)**(j+1))/2)
        assert f >= 1-(j+1)*q-TOL
        if j+1 < votes:
            addresses = np.arange(dimension).reshape((2,)+(notes,)*votes)
            swap = addresses.swapaxes(1, j+2).ravel()
            assert np.array_equal(swap[swap], np.arange(dimension))
            control = unpack.T@unpack[swap]
            assert np.allclose(control@control.T, np.eye(dimension))
            # No readout, trace-out or branch selection feeds the next tick.
            rho = active(decoded, unpack.T[:, swap])
