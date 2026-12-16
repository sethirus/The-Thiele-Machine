"""Compare two-view programs with raw table evaluation, including dirty words."""
from collections import Counter
from itertools import permutations, product

import numpy as np
import pytest

from research.uncomputation.algebraic.chains import chainprog as cp


def test_all_two_bit_encodings():
    # Directly enumerate arbitrary P and Q, including nonlinear reads.
    reads = list(product(range(2), repeat=4))
    for code in permutations(range(4)):
        realized = set()
        for p, q in product(reads, repeat=2):
            result = {tuple(p[r] ^ q[r ^ c] for c in code) for r in range(4)}
            if len(result) == 1:
                realized.update(result)
        assert realized == {g for g in reads if sum(g) % 2 == 0}


def check(k, n, inputs):
    w = k - 1
    p = cp.gen_two_reads(k, n)
    assert p.widths == [w, w] and p.out == 0
    assert len(p.ins) == 3 * 2**n - 2
    items = Counter(item for _, _, _, item in p.ins)
    assert items == {'x0': 2**n, **{f'f{i}': 2**(n+1-i) for i in range(1, n+1)}}
    for target, _, controls, item in p.ins:
        assert controls == (() if item == 'x0' else (1-target,))
    # Keep the target and helper arbitrary, including invalid label codes.
    x = inputs[:, 0]
    fs = inputs[:, 1:1+k*n].reshape(len(x), n, k)
    regs = [inputs[:, 1+k*n:1+k*n+w].T.copy(), inputs[:, 1+k*n+w:].T.copy()]
    expected = [r.copy() for r in regs]
    y = x.copy()
    for i in range(n):
        y = fs[np.arange(len(x)), i, y]
    for j in range(w):
        expected[0][j] ^= (y >> j) & 1
    p.run(regs, x, fs)
    for actual, wanted in zip(regs, expected, strict=True):
        np.testing.assert_array_equal(actual, wanted)


@pytest.mark.parametrize("k,n", [(2, 0), (2, 5), (3, 2), (4, 1), (5, 0)])
def test_every_start(k, n):
    data = np.array(list(product(range(k), repeat=1+n*k)), dtype=np.int64)
    states = np.array(list(product(range(2), repeat=2*(k-1))), dtype=np.int64)
    check(k, n, np.hstack((np.repeat(data, len(states), axis=0),
                            np.tile(states, (len(data), 1)))))


@pytest.mark.parametrize("k,n", [(3, 8), (4, 7), (5, 6), (8, 5), (17, 4)])
def test_longer(k, n):
    rng = np.random.default_rng(835 + k)
    check(k, n, np.hstack((rng.integers(k, size=(256, 1+n*k)),
                            rng.integers(2, size=(256, 2*(k-1))))))


def test_direct_clocks():
    for n in range(1, 6):
        actual = cp.gen_two_reads(3, n).counts()
        assert actual["reg_bits"] == cp.gen_direct_k3_cm(n).counts()["reg_bits"] == 4
        assert actual["ops"] < cp.gen_direct_k3_cm(n).counts()["ops"] == (5*3**n-3)//2
        actual = cp.gen_two_reads(4, n).counts()
        assert actual["reg_bits"] == cp.gen_direct_b2(n).counts()["reg_bits"] == 6
        assert actual["ops"] < cp.gen_direct_b2(n).counts()["ops"] == (7*4**n-4)//3


class Tables:
    """Deny access to every input except the item declared by the gate."""
    def __init__(self, item, data):
        self.item, self.data = item, data

    def __getitem__(self, key):
        assert isinstance(key[1], int) and self.item == f'f{key[1]+1}'
        return self.data[key]


def replay(p, x, fs, regs):
    for target, fn, controls, item in p.ins:
        if fn == 'WIPE':
            assert not controls and item is None
            regs[target].fill(0)
            continue
        assert target not in controls and len(controls) <= 2
        visible = {j: regs[j] for j in controls}
        regs[target] ^= fn(visible, x if item == 'x0' else None, Tables(item, fs))


@pytest.mark.parametrize("k", [2, 3, 4, 5])
@pytest.mark.parametrize("n", [1, 2, 3, 4, 5, 7, 8])
def test_same_inputs_and_dirty_words(k, n):
    rng = np.random.default_rng(838 + k*n)
    batch = 48
    x = rng.integers(k, size=batch)
    tables = rng.integers(k, size=(batch, n, k))
    answer = x.copy()
    for i in range(n):
        answer = tables[np.arange(batch), i, answer]

    def visits(length):
        if length == 1:
            return 1
        return 2*(visits(length//2) + visits((length+1)//2))

    def cost(length):
        if length == 1:
            return 1
        return 4 + 2*(cost(length//2) + cost((length+1)//2))

    programs = [cp.gen_two_reads(k, n)]
    for rep, top, extra in [(cp.Matrix(k), 'linear', 2)] + (
            [(cp.Affine2, 'constleaf', 6)] if k == 2 else []):
        word = cp.gen_tree(rep, n, top)
        assert sum(word.widths) == (6 if extra == 6 else 3*k*k + (k-1).bit_length())
        assert len(word.ins) == 2*cost(n)+extra
        if n & (n-1) == 0:
            assert 3*len(word.ins) == 14*n*n - 8 + 3*extra
        assert sum(item == 'x0' for _, _, _, item in word.ins) == 2
        assert sum(item not in (None, 'x0') for _, _, _, item in word.ins) == 2*visits(n)
        programs.append(word)
    if k == 2:
        programs.append(cp.gen_direct_k2(n))
    if k == 3 and n <= 4:
        programs.append(cp.gen_direct_k3_cm(n))
    if k == 4 and n <= 4:
        programs.append(cp.gen_direct_b2(n))
    for p in programs:
        packed = p.name.startswith("direct k=3")
        regs = [rng.integers(4, size=(1, batch)) if packed
                else rng.integers(2, size=(w, batch)) for w in p.widths]
        expected = [r.copy() for r in regs]
        for j, row in enumerate(expected[p.out]):
            row ^= answer if packed else ((answer >> j) & 1)
        replay(p, x, tables, regs)
        for got, want in zip(regs, expected, strict=True):
            np.testing.assert_array_equal(got, want)


@pytest.mark.parametrize("k,steps", [(2, 43), (3, 67), (4, 91)])
@pytest.mark.parametrize("n,s,m,clean", [(8, 4, 0, True), (6, 2, 4, True), (11, 3, 2, False)])
def test_first_square(k, steps, n, s, m, clean):
    from research.uncomputation.algebraic.chains import strip
    t, walk = strip.bfs(n, s, m, clean, want_play=True)
    price = strip.price_clean if clean else strip.price_reach
    assert t == price(n, s, m)
    first = sum(i == 1 and kind != "wipe" for i, kind in walk)
    b = (k - 1).bit_length()
    p = cp.gen_pebble(walk, s, b, k)
    assert p.counts()["erasures"] == m
    assert len(p.ins) == t + (4*(k-1)-1)*first
    if n == 8:
        assert (t, first, len(p.ins)) == (25, 6, steps)
    rng = np.random.default_rng(839)
    x = rng.integers(k, size=512)
    fs = rng.integers(k, size=(512, n, k))
    expected = [np.zeros((b, len(x)), dtype=np.int64) for _ in range(s)]
    regs = [r.copy() for r in expected]
    y = x.copy()
    for i in range(1, n+1):
        y = fs[np.arange(len(x)), i-1, y]
        if i in p.final_slot:
            for j in range(b):
                expected[p.final_slot[i]][j] = (y >> j) & 1
    assert n in p.final_slot and (not clean or len(p.final_slot) == 1)
    replay(p, x, fs, regs)
    np.testing.assert_array_equal(regs, expected)
