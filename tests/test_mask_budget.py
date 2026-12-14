"""Rational checks for the two finite-width decisions. No logarithm rounding."""
from fractions import Fraction as F
from math import comb
from itertools import product

N = 10**6


def table(n):
    # Total masses by flip count. Derive binomial rows two different ways.
    for bias in (1, 3):
        row = [1]
        for _ in range(n):
            row = [bias*x+y for x, y in zip(row+[0], [0]+row)]
        assert row == [comb(n, k)*bias**(n-k) for k in range(n+1)]
        assert sum(row) == (1+bias)**n
        yield [F(x, (1+bias)**n) for x in row]


def overlap(n, k):
    uniform, actual = table(n)
    slope = F(3**(n-k), 2**n)
    common = sum(min(x, slope*y) for x, y in zip(actual, uniform))
    assert common == sum(actual[k:]) + slope*sum(uniform[:k])
    return slope, common


def test_decoder_envelope():
    # Each mask at the current round leaves a legal decoder for the
    # previous round. Its individual chance is at most the previous cap.
    cap, rounds = F(1), 0
    for k, duration, decay, equilibrium, ceiling in (
        (39, 100000, 7870, 852, 921),
        (40, 500000, 2998, 746, 788),
        (41, 400000, 1113, 670, 747),
    ):
        rate, common = overlap(78, k)
        c, b = F(decay, 10**9), F(equilibrium, 1000)
        assert 0 < c < common < 1
        assert rate / (2*common) < b < cap
        # (1-common)^duration < (1+c)^(-duration).
        first_four = sum(comb(duration, i)*c**i for i in range(4))
        assert b + (cap-b)/first_four < F(ceiling, 1000)
        cap = F(ceiling, 1000)
        rounds += duration
    assert rounds == N and cap < F(3, 4)


def test_uniform_substitution_exact_card_minimum():
    # The complementary test (no alarm) succeeds on at most half
    # the uniform masks, and has cap one.
    slope, common = overlap(88, 44)
    assert N*(common-slope/2) > F(1, 4)
    fair, biased = table(89)
    assert sum(fair[45:]) == F(1, 2)
    assert N*sum(biased[45:]) < F(1, 4)


def test_two_bad_votes_restore_the_qubit():
    fair, actual = table(87)
    assert sum(fair[44:]) == F(1, 2)
    q = sum(actual[44:])
    # Even counting just perfect runs, split the days in half
    # before using the union bound on each independent block.
    assert N % 2 == 0 and 1-N*q/2 > 0
    assert (1-N*q/2)**2 > F(3, 4)
    # No error plus exactly two independent errors. Bound the
    # remaining good-vote factors below by the union bound.
    assert 1-N*q <= F(3, 4) < (1-N*q)*(1+comb(N, 2)*q*q)


def test_equal_notes_and_parity_on_small_odd_words():
    for n in (1, 3, 5, 7):
        full = 2**n-1

        def unpack(w):
            out = int(w.bit_count() > n//2)
            return out, w ^ (full*out)

        for mask in range(full+1):
            b, note = unpack(mask)
            assert unpack(full ^ mask) == (1-b, note)
        for x, y in product(range(full+1), repeat=2):
            err = unpack(x)[0] ^ unpack(y)[0]
            for bit in (0, 1):
                mid = unpack(bit*full ^ x)[0]
                assert unpack(mid*full ^ y)[0] == bit ^ err
