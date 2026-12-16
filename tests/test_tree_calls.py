"""Whole child calls use exactly one input per operation, including table calls."""
from itertools import product

import numpy as np
import pytest

from research.uncomputation.algebraic import regprog as rp


def instructions(first, v=1, target=0):
    if v >= first:
        yield target, (), v, None
        return
    x, y = (target+1) % 3, (target+2) % 3
    for stage in range(4):
        yield target, (x, y), v, stage
        yield from instructions(first, 2*v + stage % 2, (x, y)[stage % 2])


class Leaf:
    def __init__(self, index, values):
        self.index, self.values = index, values

    def __getitem__(self, key):
        assert key == (slice(None), self.index)
        return self.values


def audit(tree, program):
    # All control bits and all four table entries vary independently.
    x, y, a, b, c, d = np.array(list(product(range(2), repeat=6)), dtype=np.int8).T
    assert program.nregs == 3 and program.field == 2
    for op, (out, pair, v, i) in zip(program.instrs, instructions(tree.first_leaf), strict=True):
        kind, dest, fn, sources = op
        assert (kind, dest, sources) == ('add', out, pair)
        if i is None:
            actual = fn({}, Leaf(v-tree.first_leaf, x), None, {})
            expected = x
        else:
            actual = fn(dict(zip(pair, (x, y))), None, None, {v: (a, b, c, d)})
            z = d & x & y
            expected = (z ^ (b & x) ^ a, z ^ (b & x) ^ (c & y), z ^ (c & y), z)[i]
        np.testing.assert_array_equal(actual, expected)


@pytest.mark.parametrize('h,count', enumerate([1, 8, 36, 148, 596, 2388]))
def test_schedule(h, count):
    tree = rp.Tree(h)
    p = rp.gen_boc(tree)
    assert p.counts()['ops'] == count
    assert 3*count + 4 == 7*4**h
    audit(tree, p)


def test_wrong_call():
    tree = rp.Tree(2)
    p = rp.gen_boc(tree)
    p.instrs[1], p.instrs[3] = p.instrs[3], p.instrs[1]
    with pytest.raises(AssertionError):
        audit(tree, p)


def test_all_height_two():
    tree = rp.Tree(2)
    p = rp.gen_boc(tree)
    # 4 leaves, 3 independent four-entry tables and all 8 starts.
    for word in range(0, 2**19, 2**15):
        bits = ((np.arange(word, word+2**15)[:, None] >> np.arange(19)) & 1).astype(np.int8)
        tables = np.zeros((len(bits), 8, 4), dtype=np.int8)
        tables[:, 1:4] = bits[:, 4:16].reshape(-1, 3, 4)
        leaves = bits[:, :4]
        start = bits[:, 16:].T.copy()
        rows = np.arange(len(bits))
        left = tables[rows, 2, 2*leaves[:, 0] + leaves[:, 1]]
        right = tables[rows, 3, 2*leaves[:, 2] + leaves[:, 3]]
        goal = start.copy()
        goal[0] ^= tables[rows, 1, 2*left + right]
        end = p.run(start, leaves, tables, rp.coef_dict(tree, tables))
        np.testing.assert_array_equal(end, goal)
