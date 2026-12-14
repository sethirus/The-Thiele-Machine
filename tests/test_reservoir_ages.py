"""Check the memory bound by two routes and compare to literal noisy wires."""
from fractions import Fraction as Q
from pathlib import Path
import re
from math import prod
from itertools import product

import pytest

from research.frame import reservoir_walk as walk
from research.frame.two_ages import compare, counts, risks


def test_two_ages_and_old_full_state():
    result = compare(Q(9, 10), 15, 7_000_000_000, 13_000_000)
    assert result.first < Q(183, 10**9)
    assert result.later < Q(701, 10**13)
    assert result.old_distance_ceiling < Q(9, 1000)
    assert result.new_distance_floor > Q(19, 1000)
    assert 1000*walk.reference_upper(15, 13_000_000) < 9*walk.UNIT


def test_joint_chain_including_wrong_votes():
    a, b = walk.successes(15, 32_000_000_000)
    assert min(a, b) > 0
    assert 1000*(a+b-walk.UNIT) > 11*walk.UNIT
    assert min(sum(row) for row in walk.matrix(15)) > walk.UNIT - 32


def test_fixed_permutation_including_nonblank_inputs():
    r = 3
    words = range(2**r)
    images = set()
    for c, z, x, y in product(range(4), words, words, words):
        f = (walk.vote(r, x.bit_count(), y.bit_count()), int(x.bit_count() > r//2), 0, 1)[c]
        images.add((c, y, z ^ (f*(2**r-1)), x))
    assert len(images) == 4 * len(words)**3


@pytest.mark.parametrize("r", [1, 3, 5])
def test_fresh_and_twice_noisy_words(r):
    q = Q(9, 10)
    first, later = risks(q, r)
    clean = walk.flips(r, 0)
    twice = [sum(clean[i]*walk.flips(r, i)[j] for i in range(r+1)) for j in range(r+1)]
    assert tuple(Q(z, 20**(2*r)) for z in twice) == counts(q*q, r)
    assert first == Q(sum(clean[r//2+1:]), 20**r)
    for bit in range(2):
        errors = sum(a*b for i, a in enumerate(clean) for j, b in enumerate(twice)
                     if walk.vote(r, abs(bit*r-i), abs(bit*r-j)) != bit)
        assert Q(errors, 20**(3*r)) == later
    assert later**2 <= ((1-q*q)*(1-q**4))**r


def literal(r, steps, bit):
    """No count reduction. Follow the two physical rows after every flip."""
    words = range(1 << r)
    mask = (1 << r)-1
    # Store followed by noise, with arbitrary former contents in the old row.
    states = {(bit*mask, mask): 1}
    for t in range(steps+1):
        following = {}
        for (x, y), weight in states.items():
            for f, g in product(words, repeat=2):
                young, old = x ^ f, y ^ g
                path = weight * 19**(2*r-f.bit_count()-g.bit_count())
                if t == 0:
                    write = int(young.bit_count() > r//2)
                else:
                    # Compare probabilities digit by digit, including both paths
                    # to a twice-flipped wire. No appeal to the count table.
                    def score(b):
                        return prod((19 if (young >> j & 1) == b else 1) *
                                    (19*19+1 if (old >> j & 1) == b else 19+19)
                                    for j in range(r))
                    write = int(score(1) > score(0))
                dest = (mask*write, young)
                following[dest] = following.get(dest, 0) + path
        states = following
    return Q(sum(w for (x, _), w in states.items() if x == bit*mask),
             20**(2*r*(steps+1)))


@pytest.mark.parametrize("r,steps", [(1, 1), (1, 8), (3, 1), (3, 2), (3, 5)])
def test_rounding_direction_and_ages(r, steps):
    for bit, low in enumerate(walk.successes(r, steps)):
        truth = literal(r, steps, bit)
        assert 0 <= truth - Q(low, walk.UNIT) < Q(1000, walk.UNIT)
        first, later = risks(Q(9, 10), r)
        assert truth >= 1-first-steps*later
    if steps >= 2:
        assert (1-2*first)**(steps-2) <= Q(walk.reference_upper(r, steps), walk.UNIT)


def test_ties_and_dimensions():
    assert risks(Q(9, 10), 2)[0] == 1-Q(19, 20)**2
    with pytest.raises(ValueError):
        walk.successes(3, 0)
    with pytest.raises(ValueError):
        compare(Q(9, 10), 2, 1, 2)


def test_card_independent_one_step():
    """Read the proposed integers, then check by the noise-polynomial route."""
    lean = (Path(walk.__file__).parent / "Ages.lean").read_text()
    raw = list(map(int, re.findall(r"^  \| (?:\d+|_) => (\d{18})$", lean, re.M)))
    editions = Path(walk.__file__).parents[2] / "monograph"
    paper = (editions / "second_vote.tex").read_text()
    printed = re.findall(r"^(\d+)&(\d{18})&(\d+)&(\d{18})\\\\$", paper, re.M)
    pairs = [(int(k), int(n)) for i, a, j, b in printed for k, n in [(i, a), (j, b)]]
    assert sorted(pairs) == list(enumerate(raw))
    for name in ["monograph.tex", "thiele_machine_math_spec.tex"]:
        assert (editions / name).read_text().count(r"\input{second_vote.tex}") == 1
    assert r"\lambda=1-140128867/D" in paper
    assert r"\frac{749393255921}{4096000000000000000}" in paper
    assert risks(Q(9, 10), 15)[0] == Q(749393255921, 4096000000000000000)
    d = 10**18
    assert len(raw) == 16 and max(raw) <= d and min(raw[8:])*10**6 >= 999998*d
    decay = Q(140128867, d)
    assert (1-32_000_000*decay)**1000 > Q(111, 10_000)
    assert Q(111, 10_000)*Q(999997, 10**6)-Q(4*32_000_000_000, d) > Q(11, 1000)

    def score(h, b):
        return raw[h] if b else -raw[15-h]

    for h, b in product(range(16), range(2)):
        weights = sum(a*c*score(i, walk.vote(15, i, j))
                      for i, a in enumerate(walk.flips(15, b*15))
                      for j, c in enumerate(walk.flips(15, h)))
        assert abs(Q(weights, 20**30) - (1-decay)*score(h, b)) <= 4


@pytest.mark.parametrize("bit", [0, 1])
def test_three_ages_share_errors_even_with_forced_writes(bit):
    """Three stores, then one joint rewrite and the final read.

    Use all nine live wire flips. A vote with the true bit written at
    every step can be wrong twice because the same wire votes again.
    """
    def vote(row):
        def weight(guess):
            return prod(10**j + (9**j if x == guess else -9**j)
                        for j, x in enumerate(row, 1))
        return int(weight(1) > weight(0))

    missing = [0, 0]
    both = final = 0
    for tape in product(range(2), repeat=9):
        weight = 19**(9-sum(tape))
        row = []
        flips = iter(tape)
        for _ in range(3):
            row = [x ^ next(flips) for x in [bit, *row]]
        first = vote(row)
        last = list(flips)
        assert len(last) == 3

        def finish(write):
            return vote([x ^ error for x, error in zip([write, *row[:2]], last, strict=True)])

        actual = finish(first)
        forced = finish(bit)
        assert actual == bit or first != bit or forced != bit
        missing[0] += weight*(first != bit)
        missing[1] += weight*(forced != bit)
        both += weight*(first != bit and forced != bit)
        final += weight*(actual != bit)

    assert 0 < missing[0] == missing[1] < 20**9
    assert both*20**9 > missing[0]*missing[1]
    assert 0 < final <= sum(missing)-both


@pytest.mark.parametrize("q", [Q(1, 10), Q(1, 2), Q(9, 10), Q(99, 100)])
def test_one_ballot_loss_causes_a_rate_ceiling(q):
    """Check the printed central-layer bound with no floating point."""
    for r in range(1, 32, 2):
        wrong = counts(q, r)
        i = (r+1)//2
        assert all(wrong[h] > wrong[r-h] for h in range(i))
        assert 0 < wrong[i] <= sum(wrong[i:]) < Q(1, 2)
        assert (r+1)**2 * wrong[i]**2 >= (1-q)/(1+q)*(1-q*q)**r


def test_full_channel_with_outgoing_wires():
    """Two one-digit rows. Compare full diagonal states from two routes.

    Matrix route uses the uniform-replacement part of local depolarization.
    Word route sums over complete flip masks. Keep even the spent wires
    until the next replacement, and use different initial distributions.
    """
    import numpy as np

    q = Q(9, 10)
    size = 32
    # Bit order is command (2), clean delivery, young and old.
    def permute(w):
        c, z, x, y = w >> 3, w >> 2 & 1, w >> 1 & 1, w & 1
        b = (walk.vote(1, x, y), x, 0, 1)[c]
        return c*8 + y*4 + (z ^ b)*2 + x

    gate = np.eye(size, dtype=int)[[permute(w) for w in range(size)]].T
    assert np.array_equal(gate.T @ gate, np.eye(size))
    masks = [Q(19**(5-w.bit_count()), 20**5) for w in range(size)]

    def step(p, cmd):
        reduced = np.trace(np.diag(p).reshape(8, 4, 8, 4), axis1=0, axis2=2)
        incoming = np.diag(np.eye(8, dtype=int)[2*cmd])
        inverse = gate.argmax(axis=1)
        rho = np.kron(incoming, reduced)[np.ix_(inverse, inverse)]
        for i in range(5):
            # Trace this digit out, tensor with I/2 and put it back.
            order = [i, *(j for j in range(5) if j != i)]
            axes = order + [5+j for j in order]
            pair = rho.reshape((2,)*10).transpose(axes).reshape(2, 16, 2, 16)
            rest = np.trace(pair, axis1=0, axis2=2)
            erased = np.kron(np.eye(2, dtype=int), rest).reshape((2,)*10)
            rho = q*rho + ((1-q)/2)*erased.transpose(np.argsort(axes)).reshape(size, size)
        predicted = [sum(p[x]*masks[permute(cmd*8 + (x & 3)) ^ y]
                         for x in range(size)) for y in range(size)]
        assert sum(predicted) == 1
        assert np.array_equal(rho, np.diag(predicted))
        return predicted

    a = [Q(i, 496) for i in range(size)]
    b = [Q(int(i == 0)) for i in range(size)]
    for cmd in (3, 1, 0, 0, 2):
        distance = sum(abs(x-y) for x, y in zip(a, b, strict=True))
        a, b = step(a, cmd), step(b, cmd)
        assert sum(abs(x-y) for x, y in zip(a, b, strict=True)) <= (1-(1-q)**5)*distance


def test_quantum_start_matches_diagonal_companion():
    """A phase, two entangled ballots and the boundary of the permutation proof."""
    import numpy as np

    # In order: two commands, incoming blank, young, old.
    def wire(x):
        c, z, y, a = x >> 3, x >> 2 & 1, x >> 1 & 1, x & 1
        b = (walk.vote(1, y, a), y, 0, 1)[c]
        return 8*c + 4*a + 2*(z ^ b) + y

    permutation = np.argsort([wire(x) for x in range(32)])
    q = 0.9

    def move(rho, cmd):
        kept = np.trace(rho.reshape(8, 4, 8, 4), axis1=0, axis2=2)
        start = np.kron(np.diag(np.eye(8)[cmd*2]), kept)
        rho = start[np.ix_(permutation, permutation)]
        # Pauli mixture, independent of the partial-trace route above.
        for i in range(5):
            bit = 1 << i
            flip = np.arange(32) ^ bit
            signs = np.where(np.arange(32) & bit, -1, 1)
            zz = np.outer(signs, signs)
            xx = rho[np.ix_(flip, flip)]
            rho = q*rho + (1-q)*(rho + xx + rho*zz + xx*zz)/4
        return rho

    def off(rho):
        return np.abs(rho - np.diag(np.diag(rho))).sum()

    rng = np.random.default_rng(1729)
    phase = np.zeros(32, complex)
    phase[[0, 3]] = [1, 1j]
    for ket in (phase, rng.normal(size=32) + 1j*rng.normal(size=32)):
        rho = np.outer(ket, ket.conjugate()) / np.vdot(ket, ket)
        diag = np.diag(np.diag(rho))
        assert off(rho) > 0.99
        for cmd in (0, 1, 2, 3, 0):
            before = off(rho)
            rho, diag = move(rho, cmd), move(diag, cmd)
            assert off(rho) <= q*before + 1e-13
            np.testing.assert_allclose(np.diag(rho), np.diag(diag), atol=1e-14, rtol=0)
            assert abs(np.trace(rho)-1) < 1e-13
            v = rng.normal(size=32) + 1j*rng.normal(size=32)
            effect = np.outer(v, v.conjugate()) / np.vdot(v, v)
            assert abs(np.trace(effect @ diag) - np.dot(np.diag(effect), np.diag(diag))) < 1e-13

    # A different admissible unitary converts phase into a readable bit.
    h = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    plus, minus = [np.outer(v, v) for v in h]
    assert np.array_equal(np.diag(plus), np.diag(minus))
    assert abs((h @ (plus-minus) @ h)[0, 0] - 1) < 1e-13
