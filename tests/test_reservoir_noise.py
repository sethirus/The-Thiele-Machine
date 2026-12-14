"""Boundary checks on actual matrices for the two-sided noise comparison."""
import math
import numpy as np
import pytest

I = np.eye(2)
PAULI = (I, np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]))


def hermitian(a):
    return (a+a.conj().T)/2


def power(x, p):
    a, u = np.linalg.eigh(x)
    return (u * a**p) @ u.conj().T


def entropy(x):
    z = np.linalg.svd(x, compute_uv=False)**2
    if not z.any():
        return 0.
    return (z[z > 0] * np.log(z[z > 0]/z.mean())).sum()/len(z)


def blocks(x):
    d = len(x)//2
    a, b, c = x[:d, :d], x[d:, d:], x[:d, d:]
    aa, bb, cc = (np.linalg.norm(y)/math.sqrt(d) for y in (a, b, c))
    return a, b, c, np.array([[aa, cc], [cc, bb]])


def sites(x):
    for k in range(round(math.log2(len(x)))):
        yield [np.kron(np.kron(np.eye(2**k), s), np.eye(len(x) >> (k+1))) for s in PAULI]


def average(x, ops):
    return sum(u @ x @ u for u in ops)/4


def generator(x):
    return sum((x-average(x, ops) for ops in sites(x)), np.zeros_like(x))


def energy(x):
    return np.vdot(x, generator(x)).real/len(x)


def noise(x, q):
    for ops in sites(x):
        x = q*x + (1-q)*average(x, ops)
    return x


def log_mean(x, p):
    logs = np.log(np.linalg.eigvalsh(x))
    return np.log(np.exp(p*logs).mean())/p if p else logs.mean()


def sample(n, seed):
    rng = np.random.default_rng(seed)
    return rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))


def cases():
    for n in (2, 4, 8, 16):
        for seed in range(5):
            u = sample(n, seed)
            yield u@u.conj().T/(4*n)
        yield np.ones((n, n))/n
        yield np.eye(n)
        yield np.diag(np.arange(n)/n)
        yield np.zeros((n, n))
    # Bell pair, zero singular values in the off-diagonal block.
    yield np.outer([1, 0, 0, 1], [1, 0, 0, 1])/2


def test_compression_and_energy_even_with_singular_blocks():
    for x in cases():
        a, b, c, m = blocks(x)
        assert np.linalg.det(m) >= -1e-12
        local = (entropy(a)+entropy(b)+2*entropy(c))/2
        assert entropy(x) <= local + entropy(m) + 1e-11
        assert energy(x) + 1e-11 >= (energy(a)+energy(b)+2*energy(c))/2 + energy(m)
        assert entropy(x) <= 2*energy(x)+1e-11
        left, right = np.linalg.svd(c, full_matrices=False)[::2]
        s = np.linalg.svd(c, compute_uv=False)
        assert 2*energy(c)+1e-11 >= energy((left*s)@left.conj().T)+energy((right.conj().T*s)@right)


def test_positive_input_is_essential_to_compression():
    # For indefinite inputs even the small size table can fail positivity.
    x = np.array([[1., 1.], [1., -1.]])
    _, _, _, m = blocks(x)
    assert np.linalg.eigvalsh(x).min() < 0
    assert energy(m) < energy(x)
    assert np.linalg.det(blocks(np.array([[0., 1.], [1., 0.]]))[3]) < 0


@pytest.mark.parametrize("q", [0.25, 0.5, 0.85])
def test_both_directions_and_unequal_exponents(q):
    for x in cases():
        n = len(x)
        y = hermitian(sample(n, 78))
        assert np.linalg.norm(noise(y, q))/math.sqrt(n) <= (
            np.mean(abs(np.linalg.eigvalsh(y))**(1+q*q))**(1/(1+q*q))+1e-10)
        x = x + .1*np.eye(n)
        z = noise(x, q)
        for p in (-0.2, (1-q*q)/3, 1-q*q, 1-q*q/2):
            v = 1-(1-p)/(q*q)
            assert log_mean(z, v) >= log_mean(x, p)-1e-10
        p = (1-q*q)/3
        r = 1-q*q/(1-p)
        g = y @ y + .1*np.eye(n)
        for second in (r, r/2):
            assert np.trace(g@z).real/n >= math.exp(log_mean(x, p)+log_mean(g, second))-1e-9


def test_noise_product_and_singular_endpoints():
    # Compare the printed product to independent replacements by a fair coin.
    for n in (2, 4, 8):
        a, b = sample(n, 812), sample(n, 813)
        x = a[:, :1] @ a[:, :1].conj().T
        y = b[:, :1] @ b[:, :1].conj().T
        q, r = .6, .3
        actual = noise(x, q)
        expected = x.reshape((2,)*(2*round(math.log2(n))))
        for i in range(expected.ndim//2):
            t = np.moveaxis(expected, (i, i+expected.ndim//2), (0, 1))
            clean = np.zeros_like(t)
            clean[0, 0] = clean[1, 1] = (t[0, 0]+t[1, 1])/2
            expected = np.moveaxis(q*t+(1-q)*clean, (0, 1), (i, i+expected.ndim//2))
        np.testing.assert_allclose(actual, expected.reshape(n, n), atol=1e-12)
        np.testing.assert_allclose(noise(actual, r), noise(x, q*r), atol=1e-12)
        assert np.vdot(actual, y) == pytest.approx(np.vdot(x, noise(y, q)), abs=1e-11)
        # For rank-one inputs the only nonzero eigenvalue is the trace.
        for p in (.2, 1-q*q/(1-r)):
            floor = x.trace().real*y.trace().real/n**(1/p+1/r)
            assert np.vdot(actual, y).real/n >= floor-1e-11
        np.testing.assert_allclose(noise(x, 0), x.trace()*np.eye(n)/n, atol=1e-12)
        np.testing.assert_allclose(noise(x, 1), x, atol=1e-12)


def test_moment_derivative_and_weights_in_the_moving_basis():
    for v in (-1.3, 0.3, 1.7):
        for n in (2, 4, 8):
            z = sample(n, 88)
            x = z@z.conj().T/n+.4*np.eye(n)
            t = 0.3
            y = noise(x, math.exp(-t))
            a, u = np.linalg.eigh(y)
            weights = sum(abs(u.conj().T@op@u)**2 for ops in sites(y) for op in ops)/(8*n)
            diff = lambda p: a[:, None]**p - a[None, :]**p
            j = -(weights*diff(1)*diff(v-1)).sum()
            e = (weights*diff(v/2)**2).sum()
            assert e == pytest.approx(energy(power(y, v/2)), abs=1e-11)
            assert entropy(power(y, v/2)) <= 2*e+1e-11
            assert j == pytest.approx(-np.vdot(power(y, v-1), generator(y)).real/n, abs=1e-11)
            def moment(h):
                return np.mean(np.linalg.eigvalsh(noise(x, math.exp(-t-h)))**(1-(1-v)*math.exp(2*h)))
            h = 1e-5
            derivative = (moment(h)-moment(-h))/(2*h)
            assert derivative == pytest.approx(v*j-2*(1-v)*np.mean(a**v*np.log(a)), abs=2e-8)


def test_dial_derivative_with_tied_eigenvalues_and_a_change_of_basis():
    # The two equal entries split along the path. Choosing another basis
    # inside their plane changes the weights but must leave the sums alone.
    u, _ = np.linalg.qr(sample(4, 174))
    a = np.array([.5, .5, 1., 2.])
    x = (u * a) @ u.conj().T
    rotated = u.copy()
    rotated[:, :2] = u[:, :2] @ np.linalg.qr(sample(2, 32))[0]
    def weights(basis):
        return sum(abs(basis.conj().T @ op @ basis)**2
                   for group in sites(x) for op in group) / 32
    w, z = weights(u), weights(rotated)
    assert not np.allclose(w, z)
    def diff(v):
        return a[:, None]**v - a[None, :]**v
    for v in (-1., 0., .5, 2.):
        for parts in (diff(v/2)**2, diff(1)*diff(v-1)):
            assert (w*parts).sum() == pytest.approx((z*parts).sum(), abs=1e-12)
        def moment(t):
            y = noise(x, math.exp(-t))
            return np.mean(np.linalg.eigvalsh(y)**(1+(v-1)*math.exp(2*t)))
        step = 1e-5
        slope = (moment(step)-moment(-step))/(2*step)
        expected = 2*(v-1)*np.mean(a**v*np.log(a)) - v*(w*diff(1)*diff(v-1)).sum()
        assert slope == pytest.approx(expected, abs=2e-8)


def trace_g(x):
    r = np.linalg.eigvalsh(x)**2
    return r @ np.log(r)


def off_gain(a, b, c):
    return trace_g(np.block([[a, c], [c.conj().T, b]])) - trace_g(a) - trace_g(b)


def test_curvature_before_averaging_signs():
    for d in (2, 4, 8):
        def pos(seed):
            m = sample(d, seed)
            return m @ m.conj().T / d + np.eye(d)
        a, b, u, v = map(pos, range(4))
        c = sample(d, 74)/(5*d)
        assert np.linalg.norm(c) < 1
        base = off_gain(a, b, c)
        assert off_gain(a+u, b+v, c) >= base-1e-10
        assert off_gain((a+u)/2, (b+v)/2, c) >= (base+off_gain(u, v, c))/2-1e-10
        y = np.block([[a, c], [c.conj().T, b]])
        t = np.block([[np.zeros_like(a), c], [c.conj().T, np.zeros_like(b)]])
        x, r = np.linalg.eigh(y)
        p = 4*x*np.log(x)+2*x
        hess = np.diag(6+4*np.log(x))
        for i in range(len(x)):
            for j in range(i):
                hess[i, j] = hess[j, i] = (p[i]-p[j])/(x[i]-x[j])
        second = np.sum(abs(r.conj().T @ t @ r)**2 * hess)
        h = 0.002
        diff = (trace_g(y+h*t)-2*trace_g(y)+trace_g(y-h*t))/h**2
        assert second == pytest.approx(diff, rel=5e-6, abs=5e-7)


def test_two_concavity_steps_with_zero_singular_values():
    rng = np.random.default_rng(14)
    for d in (2, 4, 8):
        for rank in (1, d):
            c = np.diag(np.r_[rng.random(rank), np.zeros(d-rank)])
            z = sample(d, 111)
            a, b = z@z.conj().T/d+np.eye(d), z.conj().T@z/d+np.eye(d)
            m = blocks(np.block([[a, c], [c, b]]))[-1]
            corner = off_gain(a, b, c)
            pinched = off_gain(np.diag(a.diagonal()), np.diag(b.diagonal()), c)
            upper = d*(trace_g(m)-trace_g(np.diag(m.diagonal()))) + 2*d*entropy(c)
            assert corner <= pinched+1e-10
            assert pinched <= upper+1e-10


def test_the_two_memory_claims_require_the_matrix_step():
    from scripts import check_closure as gate
    from research.frame import check_noise
    review = gate.REVIEWS["L-91o"]
    assert review.requires == ("L-91n",)
    assert {f"research/frame/{m}.lean" for m in check_noise.REPORTS} <= review.files.keys()
    assert gate.inventory(gate.ROOT)["L-91o"].track == "Proof"
    assert "L-91n" in gate.RESEARCH_DEPENDENCIES["L-91o"]
    for key in ("RESERVOIR-LIMIT", "RESERVOIR-READ"):
        assert "L-91o" in gate.RESEARCH_DEPENDENCIES[key]


def test_noise_reports_fail_closed():
    from research.frame import check_noise
    modules = list(check_noise.REPORTS)
    for dep, target in (("ScaleGain", "TileGain"), ("BlockGain", "WeightedGain"),
                        ("TileGain", "WeightedGain"), ("WeightedGain", "MeanGain"),
                        ("MeanGain", "JoinedGain")):
        assert modules.index(dep) < modules.index(target)
    assert "bound" in check_noise.REPORTS["JoinedGain"]
    chain = ["JoinedGain", "CornerAxes", "FreeCorner", "ContinuousGain", "ClosedGain",
             "TraceTotal", "BlockEntropy", "BlockEnergy", "BlockStep", "WireScalar",
             "WireBase", "TwoCopies", "PauliBuilt", "AllWires", "TraceWeights",
             "WireWeights", "DialWeights", "TraceSecant", "TracePath", "PowerShift",
             "DialPath", "SortedTrace", "WirePath", "WashSite", "BlockSite", "WashProduct",
             "WireNoise", "WashClock", "WireBounds", "TestAxes", "PowerOrder", "TestPair",
             "WashLimits", "WireGauge", "ClosedWash", "SignedWash"]
    assert modules.index("TwoDials") < modules.index("WireBounds")
    assert "actual" in check_noise.REPORTS["WireNoise"]
    assert "equation" in check_noise.REPORTS["WashClock"]
    assert {"geometric", "reverse", "forward"} <= set(check_noise.REPORTS["WireBounds"])
    assert "pairBound" in check_noise.REPORTS["ClosedWash"]
    assert "forward" in check_noise.REPORTS["SignedWash"]
    assert modules.index("ForwardDial") < modules.index("DialWeights")
    assert "channel" in check_noise.REPORTS["DialWeights"]
    assert "trace" in check_noise.REPORTS["TracePath"]
    assert "moving" in check_noise.REPORTS["DialPath"]
    assert "wires" in check_noise.REPORTS["WirePath"]
    assert modules.index("WireBend") < modules.index("WireScalar")
    assert "arbitrary" in check_noise.REPORTS["TwoCopies"]
    assert "entropy" in check_noise.REPORTS["AllWires"]
    assert [m for m in modules if m in chain] == chain
    assert "choose_axes" in check_noise.REPORTS["CornerAxes"]
    assert "bound" in check_noise.REPORTS["ClosedGain"]
    assert "inequality" in check_noise.REPORTS["BlockEntropy"]
    assert "inequality" in check_noise.REPORTS["BlockEnergy"]
    assert "step" in check_noise.REPORTS["BlockStep"]
    for module, names in check_noise.REPORTS.items():
        reports = ["'" + (name if "." in name else f"{module}.{name}") +
                   "' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names]
        check_noise.verify(module, "\n".join(reports))
        # Reversing a single line is the identity. Substitute a wrong name in that case.
        wrong_order = reports[::-1] if len(reports) > 1 else [reports[0].replace(module, "Other")]
        for bad in (reports[:-1], wrong_order, reports+["extra"],
                    reports[:-1]+[reports[-1].replace("propext", "sorryAx")]):
            with pytest.raises(ValueError):
                check_noise.verify(module, "\n".join(bad))


def test_two_snapshot_remainder_noncommuting_and_tied():
    # No zero slope assumption here. The first eigenvalue is repeated in
    # both spectra, with different eigenspaces. The middle case is X = Y.
    u, _ = np.linalg.qr(sample(4, 23))
    v, _ = np.linalg.qr(sample(4, 98))
    x, y = np.array([1., 1., 2., 3.]), np.array([1., 1., 1.5, 4.])
    a = (u*x) @ u.conj().T
    slope = (u*(2*x + 4*x*np.log(x))) @ u.conj().T
    nodes, weights = np.polynomial.legendre.leggauss(48)
    for w, z in ((v, y), (u, x), (u, y)):
        t = (w*z) @ w.conj().T - a
        direct = 2*(z**2 @ np.log(z) - x**2 @ np.log(x)) - np.vdot(slope, t).real
        cross = abs(u.conj().T @ t @ w)**2
        integral = sum(q*(1-s)*np.sum(cross*(6+4*np.log((1-s)*x[:, None]+s*z)))
                       for s, q in zip((nodes+1)/2, weights/2))
        assert integral == pytest.approx(direct, abs=1e-11)
