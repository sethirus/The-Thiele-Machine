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


def deficit(prob):
    positive = prob[prob > 0]
    assert positive.sum() == pytest.approx(1)
    return positive @ np.log(positive*len(prob))


def signs(delta):
    vals = np.linalg.eigvalsh(delta)
    d = abs(vals).sum()/2
    assert d > 1e-10
    return d, max(deficit(np.maximum(side, 0)/d) for side in (vals, -vals))


def test_signed_ceiling_at_64():
    a, p, eps = Q(1, 4), Q(1, 8), Q(1, 4)
    coeff = a/(1-p-a)/(1-a)
    f = 1/(2*a)
    h = 23
    assert (a*64+1)/(1-a) <= h
    m = (h/eps+64+f+1/a)/eps
    assert m == 648
    # Divide costs in nats by ln 2 >= 2/3.
    assert 2+1/p+coeff*(64+Q(3, 2)*(f+(m+h/eps)/2**46)) < 46


@pytest.mark.parametrize("q", [0.2, 0.5, 0.9, 0.99])
@pytest.mark.parametrize("rank", [1, 3, 8])
def test_signed_concentration_after_cancelling(q, rank):
    rng = np.random.default_rng(237+rank)

    def sample(cols):
        return rng.normal(size=(8, cols))+1j*rng.normal(size=(8, cols))

    def state():
        z = sample(rank)
        x = z @ z.conj().T
        return x/x.trace()

    x, y = state(), state()
    a = q*q
    f = 1/(2*a)
    p = (1-a)/4
    rate = a/(1-p-a)
    for k in [2, 0, 1, 0]:
        d, h = signs(x-y)
        u = np.linalg.qr(sample(8))[0]
        x, y = (u @ reset(z, k) @ u.conj().T for z in (x, y))
        b, j = signs(x-y)
        assert np.linalg.norm(x@y-y@x) > 1e-12
        after = []
        for z in (x, y):
            out = noise(z, q)
            assert deficit(np.linalg.eigvalsh(out)) <= a*deficit(np.linalg.eigvalsh(z))+1e-12
            after.append(out)
        x, y = after
        e, end = signs(x-y)
        c = k*math.log(2)
        cost = (d*(h+c+f)+(d-e)/a)/e
        assert d+1e-12 >= b >= e > 0
        assert b*j <= d*(h+c)+d/2+d-b+1e-12
        assert e*end <= a*d*(h+c)+d/2+d-e+1e-12
        assert j <= cost and end <= a*cost
        assert math.log(1-e/b) >= -math.log(2)/p-rate*j


def test_eight_places_need_the_normalization_term():
    u = np.array([0.5, 0.0]+[1/12]*6)
    v = u.copy()
    v[:2] = u[1::-1]
    t, survivor = signs(np.diag(u-v))
    assert t == 0.5
    assert survivor == pytest.approx(math.log(8))
    for initial in (u, v):
        correction = t*survivor-deficit(initial)
        assert correction == pytest.approx(math.log(3)/2)
        assert 0.5 < correction <= 0.5-t*math.log(t)


def log_mean(x, v):
    vals = np.linalg.eigvalsh(x)
    if v > 0:  # A singular test is allowed at the final read.
        assert vals.min() >= 0
        return math.log(np.mean(vals**v))/v
    assert vals.min() > 0
    logs = np.log(vals)
    if v == 0:
        return logs.mean()
    return (np.logaddexp.reduce(v*logs)-math.log(len(x)))/v


@pytest.mark.parametrize("q", [0.25, 0.5, 0.8, 0.95])
def test_pull_back_four_steps(q):
    rng = np.random.default_rng(913)
    p = (1-q*q)/3
    v = p
    effect = np.diag([0.0]*4+[1.0]*4)
    lower = -math.log(2)/p
    trace = []
    for j, k in enumerate([1, 0, 2, 1], 1):
        after_noise = noise(effect, q)
        w = 1-(1-v)/(q*q)
        assert w < 0
        assert log_mean(after_noise, w)+1e-10 >= log_mean(effect, v)
        u = np.linalg.qr(rng.normal(size=(8, 8))+1j*rng.normal(size=(8, 8)))[0]
        trace.append((k, u))
        y = u.conj().T @ after_noise @ u
        # Prepared state is the first basis vector on the replaced wires.
        retained = 8 >> k
        effect = np.kron(np.eye(1 << k), y[:retained, :retained])
        weight = q**(2*j)/(1-p-q**(2*j))
        assert weight == pytest.approx(-1/w)
        lower -= weight*k*math.log(2)
        assert log_mean(effect, w) >= lower-1e-10
        v = w
    z = np.diag([1.0]+[0.0]*7)
    prediction = np.trace(z @ effect).real
    assert math.log(prediction) >= lower+math.log(8)/v-1e-10
    for k, u in reversed(trace):
        z = noise(u @ reset(z, k) @ u.conj().T, q)
    assert prediction == pytest.approx(np.trace(z[4:, 4:]).real)


def test_four_step_exclusion():
    a, p = Q(1, 4), Q(1, 6)
    weights = [a**j/(1-p-a**j) for j in range(1, 5)]
    assert weights == [Q(3, n) for n in (7, 37, 157, 637)]
    assert 2+1/p+64*sum(weights)+138*weights[-1] < 43


@pytest.mark.parametrize("probabilities", [(1., 0.), (.75, .25), (.5, .5)])
def test_delivery_charge_and_saturation(probabilities):
    # Changing the basis makes the new state non-diagonal in the first two cases.
    basis = np.array([[1, 1j], [1j, 1]]) / np.sqrt(2)
    fresh = basis @ np.diag(probabilities) @ basis.conj().T
    factor = 2 * sum(p*p for p in probabilities)
    signed = np.array([[0, 1j], [-1j, 0]])
    equal_blocks = np.kron(np.eye(2), signed)
    correlated = np.outer([1, 0, 0, 1], [1, 0, 0, 1]) - np.eye(4)/2
    for x, sharp in [(equal_blocks, True), (correlated, False),
                     (correlated + equal_blocks, False)]:
        kept = np.trace(x.reshape(2, 2, 2, 2), axis1=0, axis2=2)
        y = np.kron(fresh, kept)
        ratio = np.vdot(y, y).real / np.vdot(x, x).real
        if sharp:
            assert ratio == pytest.approx(factor)
        else:
            assert ratio < factor


def test_past_charge_needs_a_fixed_box():
    # At the worst per-tick equality the part carried from s ticks ago is t**s.
    t, c = Q(2, 5), Q(3)
    b = t*c/(1-t)
    for s in range(12):
        for cap in (Q(0), Q(8), b + (1/t)**s):
            start = cap
            for _ in range(s):
                start = t*(start+c)
            assert start == b + t**s*(cap-b)
            if cap > 8:
                assert start == b+1  # A growing cap need not wash out.


def test_two_histories_use_half_the_signed_difference():
    # A coherent start and a classical mixture on two wires.
    v = np.array([1, 0, 0, 1j])/np.sqrt(2)
    x = np.outer(v, v.conj())
    y = np.diag([0., .5, .5, 0.])
    weight = lambda a: len(a)*np.vdot(a, a).real
    assert weight(x) == pytest.approx(4.)
    assert weight(y) == pytest.approx(2.)
    assert weight((x-y)/2) == pytest.approx(1.5)
    assert weight(x-y) > max(weight(x), weight(y))


@pytest.mark.parametrize("rank", [1, 3, 8])
def test_singular_moment_bounds_are_sharp_before_noise(rank):
    # Zeros outside the support matter. All means divide by eight, not rank.
    g = np.zeros(8)
    g[:rank] = 8/rank
    q, p = .5, 1/16
    r = 1-q*q/(1-p)
    power = np.mean(g**2)
    assert np.mean(g) == pytest.approx(1)
    assert np.mean(g**(1+q*q)) == pytest.approx(power**(q*q))
    assert np.mean(g**r)**(1/r) == pytest.approx(power**(-(1-r)/r))
    # If the normalization condition on g is dropped, the second bound fails.
    half = g/2
    assert np.mean(half**r)**(1/r) < np.mean(half**2)**(-(1-r)/r)


@pytest.mark.parametrize("q", [0.01, 0.5, 0.99])
def test_uniform_cutoff_chosen_before_the_box(q):
    # Compute the cutoff without choosing a circuit or a separating pair.
    ln2, eps = math.log(2), 0.25
    theta = 2*q*q/(1+q*q)
    base = q*q/((1-q*q)*(1-theta))
    c = 1.1*base
    p = (1-q*q)*(1-base/c)/2
    B = q*q/(1-p-q*q)
    C = B/(1-theta)
    assert 0 < p < 1-q*q and base < C < c
    log_a = math.log(eps) - ln2/p + 2*B*math.log(eps/2)
    b, d = theta*ln2/(1-theta), 2*math.log(1/eps)
    h = max(-math.log(C*ln2), ln2+C*(b+d)-log_a)
    cutoff = max(1, math.floor(h/((c-C)*ln2))+1)
    for k in (cutoff, 2*cutoff, 100*cutoff):
        # W=1, last separating length k-1, k, and a far longer suffix.
        for t in (0, k-1, k, k*k):
            if t and t*(log_a+math.log(t)) > C*(k*t*ln2+b*k+d):
                continue
            assert math.log(t+1) <= C*ln2*k+h <= c*ln2*k


def test_signal_replay_keeps_both_proof_chains_and_rejects_partial_output():
    from research.frame import check_signal as replay

    modules = [*replay.check_noise.REPORTS, *replay.BASE, *replay.SIGNAL]
    assert len(set(modules)) == len(modules)
    assert modules.index("SignedWash") < modules.index("SignalSize")
    assert modules.index("PortPower") < modules.index("SignalPort")
    assert modules.index("SignalStep") < modules.index("SignalRun")
    assert "ceiling" in replay.SIGNAL["SignalChain"]
    assert modules.index("PortHistory") < modules.index("SignalEcho") < modules.index("SignalWindow")
    assert "ceiling" in replay.SIGNAL["SignalWindow"]
    for module, names in replay.SIGNAL.items():
        lines = [replay.check_reservoir.report(module, name) for name in names]
        replay.verify(module, "\n".join(lines))
        for bad in (lines[:-1], lines[::-1], lines+["warning"],
                    [lines[0].replace("propext", "sorryAx"), *lines[1:]]):
            with pytest.raises(ValueError):
                replay.verify(module, "\n".join(bad))


@pytest.mark.parametrize("sgn", [1, -1])
def test_signal_loss_selects_either_sign_on_a_rank_deficient_input(sgn):
    # A single exceptional value among eight gives one sign more than
    # half the space. Reversing the signal makes the other sign pay.
    q = .55
    p = .3
    r = 1-q*q/(1-p)
    x = sgn*np.diag([4., -2., -2., 0., 0., 0., 0., 0.])
    y = noise(x, q)
    mass = np.mean(abs(np.diag(x)))
    out = np.mean(abs(np.linalg.eigvalsh(y)))
    plus = np.diag(np.diag(y) >= 0).astype(float)
    minus = np.eye(8)-plus
    assert (np.trace(plus) > 4) == (sgn < 0)
    terms = []
    for effect, sign in [(minus, x), (plus, -x)]:
        g = np.diag(np.maximum(np.diag(sign), 0)) * (2/mass)
        assert np.trace(g)/8 == pytest.approx(1)
        err = np.trace(effect @ noise(g, q)).real/8
        terms.append(err)
        if np.trace(effect) >= 4:
            power = np.trace(g @ g).real/8
            assert err >= .5**(1/p)*power**(-(1-r)/r)-1e-12
    assert sum(terms) == pytest.approx(1-out/mass)


def test_depth_replay_traces_the_states_through_the_numerical_comparison():
    from research.frame import check_signal as replay

    modules = [*replay.BASE, *replay.SIGNAL]
    for before, after in (("SuffixRate", "SignalDepth"), ("SignalWindow", "SignalDepth"),
                          ("SignalDepth", "SignalStates"), ("SignalDepth", "SignalExample")):
        assert modules.index(before) < modules.index(after)
    assert set(replay.SIGNAL["SignalDepth"]) == {"uneven", "trial", "uniform"}
    assert {"earlier", "actualPair"} <= set(replay.SIGNAL["SignalStates"])
    assert {"depth64", "earlier"} <= set(replay.SIGNAL["SignalExample"])


@pytest.mark.parametrize("q", [0.15, 0.5, 0.95])
def test_two_different_pasts_enter_a_common_suffix_with_the_right_scale(q):
    from tests.test_reservoir_noise import noise

    # One fresh wire arrives on every earlier tick. The common stretch
    # begins with no delivery and ends by replacing that wire.
    left, right = [noise(np.diag(v), q) for v in ([1., 0.], [0., 1.])]
    theta = 2*q*q/(1+q*q)
    for state in (left, right):
        assert math.log(2*np.trace(state @ state).real) <= theta*math.log(2)/(1-theta)
    x = (left-right)*2/2
    assert np.mean(np.linalg.eigvalsh(x)**2) == pytest.approx(q*q)
    for tick in range(1, 4):
        left, right, x = (noise(v, q) for v in (left, right, x))
        assert x == pytest.approx(left-right)
        assert np.mean(abs(np.linalg.eigvalsh(x))) == pytest.approx(q**(1+tick))
    assert noise(reset(x, 1), q) == pytest.approx(np.zeros_like(x))
