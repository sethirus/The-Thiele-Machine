"""Exact checks of the two filing rules in the first part of Workings."""
from collections import Counter
from fractions import Fraction as F
from math import comb


def masks(n, p):
    return {i: p**i.bit_count()*(1-p)**(n-i.bit_count()) for i in range(2**n)}


def test_four_equal_drawers_with_zero_weight_starts():
    # Into each label put the words with the same parities of the
    # first and last pair. Every mask acts on a label, in either order.
    def label(x):
        return (x ^ (x >> 1)) & 0b0101

    starts = {0: F(1, 2), 1: F(1, 3), 4: F(1, 6), 5: F(0)}
    drawers = Counter(map(label, range(16)))
    assert drawers == {i: 4 for i in starts}
    lifted = {x: starts[label(x)]/drawers[label(x)] for x in range(16)}
    for x, q in lifted.items():
        assert 16*q == 4*starts[label(x)]
    for p in (F(1, 4), F(1, 2)):
        slips = masks(4, p)
        direct, filed = Counter(), Counter()
        for m, chance in slips.items():
            for x, w in lifted.items():
                assert label(x ^ m) == label(x) ^ label(m)
                filed[label(x ^ m)] += chance*w
            for i, w in starts.items():
                direct[i ^ label(m)] += chance*w
        assert filed == direct
        assert sum(direct.values()) == 1
        if p == F(1, 2):
            assert set(direct.values()) == {F(1, 4)}


def test_equal_card_counts_alone_do_not_supply_moves():
    # Exactly half the cube lies on each side. The first exchange
    # splits two starts from the same side between different finishes.
    def label(x):
        return x.bit_count() > 1

    assert sum(map(label, range(8))) == 4
    assert label(0) == label(2)
    assert label(0 ^ 1) != label(2 ^ 1)


def test_one_card_in_the_first_drawer():
    # Half the initial probability in each drawer, uniform inside.
    # Count transitions to the all-zero word by Hamming weight.
    n, p = 128, F(1, 4)
    q0 = (1-p)**n
    others = sum(comb(n, d)*p**d*(1-p)**(n-d) for d in range(1, n+1))
    assert others == 1-q0
    q = (q0 + others/(2**n-1))/2
    assert q < q0 < F(1, 2**48)
    # Fair noise puts equal weight on *words*, irrespective of the start.
    assert F(1, 2**n) < F(1, 2**48)
