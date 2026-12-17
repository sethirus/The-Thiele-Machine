"""Compare the borrowed-bit program to direct table lookup, including the spill."""
import numpy as np

from research.uncomputation.algebraic import carry, regprog as rp


def check(h, leaves, tables, initial):
    tree = rp.Tree(h)
    coef = rp.coef_dict(tree, tables)
    answers = rp.true_values(tree, leaves, tables)
    for p in (False, True):
        prog = carry.generate(tree, p)
        counts = prog.counts()
        assert counts["ops"] == len(prog.trace) == carry.costs(h)[p]
        assert counts["reg_bits"] == 3 and counts["irreversible"] == 0
        for v, (op, t, _, reads) in zip(prog.trace, prog.instrs):
            assert op == 'add' and t in range(3)
            assert 1 <= v <= tree.N
            assert sorted((t, *reads)) == ([t] if tree.is_leaf(v) else [0, 1, 2])
        expected = initial.copy()
        expected[0] ^= answers[:, 1]
        if p and h:
            expected[2] ^= answers[:, 3]
        got = prog.run(initial.copy(), leaves, tables, coef)
        np.testing.assert_array_equal(got, expected)


def test_all_starts_and_inputs():
    for h in range(3):
        m = 2**h
        n = m + 4*(m-1)
        i = np.arange(2**n)
        bits = ((i[:, None] >> np.arange(n)) & 1).astype(np.int8)
        tables = np.zeros((len(i), 2*m, 4), dtype=np.int8)
        tables[:, 1:m] = bits[:, m:].reshape(len(i), m-1, 4)
        for mask in range(8):
            initial = np.repeat(((mask >> np.arange(3)) & 1).astype(np.int8)[:, None], len(i), axis=1)
            check(h, bits[:, :m], tables, initial)


def test_deeper_programs():
    rng = np.random.default_rng(875)
    assert carry.costs(2) == (32, 26)
    for h in range(3, 8):
        leaves, tables = rp.random_instances(rp.Tree(h), 1024, rng)
        check(h, leaves, tables, rng.integers(0, 2, size=(3, 1024), dtype=np.int8))
