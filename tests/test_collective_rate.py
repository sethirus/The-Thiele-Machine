"""Small exact controls for the finite-size lower-bound proof."""
from fractions import Fraction as F
from math import comb, exp, log, sqrt
from itertools import product

import pytest

from research.frame.collective_rate import enclosure, source, wash, write


def test_revision_must_match():
    with pytest.raises(ValueError):
        source(b"An older draft with the same title")


@pytest.mark.parametrize("q,lower", [(F(1, 2), 421097686), (F(9, 10), 10377738170),
                                     (F(99, 100), 223337813714)])
def test_rates(q, lower):
    lo, hi = enclosure(q*q, 1024)
    assert lower < lo*10**9 < hi*10**9 < lower+1
    assert hi < q*q / (1-q*q)**2


def test_both_poles_and_remainders():
    for n, k in product((1, 3, 5, 7), (4, 5, 7)):
        image = set()
        for x, letter in product(range(2**n), (0, 1, None)):
            result = write(x, n, k, letter)
            out, tag, flip, rem = result
            assert tag == letter and rem < 2**(k-3)
            before, after = x.bit_count() > n//2, out.bit_count() > n//2
            assert after == (before if letter is None else letter)
            assert before ^ after == flip
            assert abs(2*out.bit_count()-n) >= abs(2*x.bit_count()-n)
            image.add(result)
        assert len(image) == 3*2**n


def test_noise_and_conditional_moments():
    # Independently enumerate the signed vote after each possible flip mask.
    for n, q in product((1, 3, 5, 7), (F(1, 5), F(1, 2), F(9, 10))):
        for wrong in range(n//2+1):
            expected = [0]*(n+1)
            p = (1-q)/2
            for mask in range(2**n):
                j = mask.bit_count()
                expected[(mask ^ (2**wrong-1)).bit_count()] += p**j*(1-p)**(n-j)
            law = wash(n, wrong, q)
            assert expected == law and sum(law) == 1
            avg = sum((n-2*i)*v for i, v in enumerate(law))
            assert avg == q*(n-2*wrong)
            assert sum((n-2*i-avg)**2*v for i, v in enumerate(law)) == n*(1-q*q)
            for t in (0.1, 0.5, 1, 3):
                moment = sum(float(v)*exp(-t*(n-2*i)/sqrt(n)) for i, v in enumerate(law))
                assert log(moment) <= -t*float(avg)/sqrt(n)+(1-q*q)*t*t/2+4*t**3/(3*sqrt(n))


def test_strictly_earlier_layer_and_binomial_ratio():
    # Exercise both marked edges of each tied group without listing the strings.
    for k in range(4, 21):
        n = k*k + (k % 2 == 0)
        divisor = 2**(k-3)
        start = 0
        positions = []
        for d in range(n//2+1):
            positions.append(start)
            end = start + comb(n, d)
            for rank in (start, end-1):
                target = rank//divisor
                back = max(i for i, x in enumerate(positions) if x <= target)
                if back:
                    assert comb(n, back-1) <= target and target*divisor < end
                    prob = F(back-1, n)
                    mode = comb(n, back-1)*prob**(back-1)*(1-prob)**(n+1-back)
                    assert mode*(n+1) >= 1
            start = end
        assert start == 2**(n-1)


@pytest.mark.parametrize("n,k", [(3, 4), (5, 5)])
def test_joint_paths_are_not_independent_votes(n, k):
    """Count reversals separately from a wrong answer after a write and two blanks."""
    q = F(3, 5)
    p = (1-q)/2
    masks = {x: p**x.bit_count()*(1-p)**(n-x.bit_count()) for x in range(2**n)}
    yes = [F(), F()]
    for bit in (0, 1):
        # Deliberately start on the opposite side for the write.
        paths = {(0 if bit else 2**n-1, 0): F(1)}
        crossing_sum = F()
        for letter in (bit, None, None):
            next_paths = {}
            for (x, reversals), mass in paths.items():
                prepared = write(x, n, k, letter)[0]
                pole = int(prepared.bit_count() > n//2)
                assert pole == bit ^ (reversals % 2)
                # In coordinates relative to the intended majority, the same
                # rank update must serve both commands and either old pole.
                relative = prepared ^ (2**n-1 if pole else 0)
                assert relative == write(x, n, k, 0)[0]
                for mask, chance in masks.items():
                    y = prepared ^ mask
                    flip = int(y.bit_count() > n//2) ^ pole
                    key = (y, reversals+flip)
                    next_paths[key] = next_paths.get(key, F()) + mass*chance
                    crossing_sum += mass*chance*flip
            paths = next_paths
            assert sum(paths.values()) == 1
        assert any(r == 2 and mass > 0 for (_, r), mass in paths.items())
        yes[bit] = sum(mass for (x, _), mass in paths.items() if x.bit_count() > n//2)
        wrong = sum(mass for (_, r), mass in paths.items() if r % 2)
        assert wrong == (1-yes[bit] if bit else yes[bit])
        assert wrong < crossing_sum
    assert yes[1] - yes[0] == 1-2*wrong


@pytest.mark.parametrize("q", [F(1, 10), F(1, 2), F(9, 10)])
def test_folded_noise_and_worst_rank(q):
    """Supplement VI.B. A smaller minority must dominate at every distance cut."""
    for n in range(1, 16, 2):
        h = n // 2
        prior = None
        for a in range(h + 1):
            law = wash(n, a, q)
            folded = [law[j] + law[n-j] for j in range(h + 1)]
            crossing = sum(law[h+1:])
            assert sum(folded) == 1 and all(v > 0 for v in folded)
            if prior:
                old, old_crossing = prior
                assert old_crossing < crossing
                # Delete the bit that changed sides. The two cut
                # boundaries contribute with opposite signs.
                rest = wash(n-1, a-1, q)
                for m in range(1, h + 1):
                    delta = sum(folded[:m]) - sum(old[:m])
                    assert delta == q * (rest[n-m] - rest[m-1]) <= 0
            prior = folded, crossing

        # Use the last rank of each tied group, including ties that
        # straddle a block of ranks sent to the same quotient.
        for k in range(4, 9):
            ends = [sum(comb(n, i) for i in range(j+1)) for j in range(h+1)]
            worst = [-1]*(h+1)
            for r in range(2**(n-1)):
                before = next(j for j, end in enumerate(ends) if r < end)
                after = next(j for j, end in enumerate(ends) if r // 2**(k-3) < end)
                worst[before] = max(worst[before], after)
            assert worst == sorted(worst)
            for j, end in enumerate(ends):
                last = (end - 1) // 2**(k-3)
                assert (ends[worst[j]-1] if worst[j] else 0) <= last < ends[worst[j]]
