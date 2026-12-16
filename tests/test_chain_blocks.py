"""Replay emitted instructions against direct binary function composition."""
import random

import pytest

from research.uncomputation.algebraic.chains import blocks


def check(n, vectors, t, bit):
    gates = tuple(blocks.program(n, t, bit=bit))
    assert len(gates) == blocks.counts(n)[bit]
    for dst, op, i in gates:
        assert dst in (0, 1)
        if op in ("always", "start"):
            assert i is None
        else:
            assert 0 <= i < n
            assert op in (("bias", "zero", "one") if bit else ("bias", "slope"))
    x, a, b, *data = vectors
    tables = list(zip(data[::2], data[1::2], strict=True))
    y = x
    for zero, one in tables:
        y = (y & one) | (~y & zero)
    expected = [a, b]
    expected[t] ^= y
    assert blocks.run(gates, tables, x, (a, b)) == tuple(expected)
    assert blocks.run(reversed(gates), tables, x, expected) == (a, b)


@pytest.mark.parametrize("n", range(10))
def test_exhaustive(n):
    # Bit j of column i is bit i of assignment j. Double the rows by
    # duplicating the old columns and adjoining one new Boolean column.
    rows, cols = 1, []
    for _ in range(2*n+3):
        cols = [c | (c << rows) for c in cols] + [((1 << rows)-1) << rows]
        rows *= 2
    assert rows == 8 * 4**n
    for t in (0, 1):
        for bit in (False, True):
            check(n, cols, t, bit)


@pytest.mark.parametrize("n,word,bit", [
    (3, 31, 53), (6, 103, 181), (10, 295, 525), (32, 9031, 15693), (64, 115719, 206861)
])
def test_scales(n, word, bit):
    assert blocks.counts(n) == (word, bit)
    assert (word < 3*2**n - 2) == (n >= 6)
    rng = random.Random(n)
    sample = [rng.getrandbits(256) for _ in range(2*n+3)]
    check(n, sample, 0, False)
    check(n, sample, 1, True)


def test_cost_and_level():
    assert blocks.counts(256) == (896270343, 1609039885)
    for n in range(1, 1000):
        h = blocks.level(n)
        assert h*(h-1) < 2*n <= h*(h+1)
        word, bit = blocks.counts(n)
        assert word <= (6*h+1) * 2**h and word <= bit <= 2*word
    with pytest.raises(ValueError):
        list(blocks.program(-1))
    with pytest.raises(ValueError):
        list(blocks.program(2, 2))
