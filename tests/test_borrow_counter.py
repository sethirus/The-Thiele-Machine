"""Check real emitted adds, including unused pairs, arbitrary floor and room."""
from itertools import permutations, product

import numpy as np
import pytest

from research.uncomputation.algebraic.chains import logspace as tour


def starts(p, batch):
    grid = np.indices([1 << w for w in p.widths.values()]).reshape(len(p.widths), -1)
    return {name: np.tile(values, (batch, 1)) for name, values in zip(p.widths, grid)}


def audit(p):
    for kind, target, reads, item, _ in p.ops:
        assert kind == 'add'
        assert target not in reads and len(reads) <= 2
        if item is not None and item != 'x0':
            assert item[0] == 'f' and len(item) == 2


def test_every_four_place_permutation_and_counter():
    p = tour.Program([('D', 2), ('C', 3)], 'all')
    table = np.array(list(permutations(range(4))))
    pairs = tour.swap_partners(table)
    tour.borrowed_step(p, ('f', 1), lambda values: values)
    audit(p)
    assert len(p.ops) == 28
    init = starts(p, len(table))
    items = {('f', 1): pairs}
    end = tour.run(p, init.copy(), items)
    assert np.array_equal(end['D'], np.take_along_axis(table, init['D'], axis=1))
    assert np.array_equal(init['C'], end['C'])
    # Dropping the final return can preserve the right answer and spoil the loan.
    p.ops.pop()
    end = tour.run(p, init.copy(), items)
    assert np.array_equal(end['D'], np.take_along_axis(table, init['D'], axis=1))
    assert not np.array_equal(init['C'], end['C'])
    with pytest.raises(ValueError):
        tour.swap_partners(np.array([[0, 0]]))


@pytest.mark.parametrize("n,k", [(1, 2), (2, 2), (1, 3)])
def test_arbitrary_initial_contents(n, k):
    p = tour.gen(n, k, model='dirty')
    q = p.params
    K, L = q['K'], q['L']
    assert set(p.widths) == {'D', 'C', 'O'}
    assert sum(p.widths.values()) == 3*q['b'] + q['lg'] + 2
    assert len(p.ops) == L*(7*2*L*n+2)+1
    audit(p)
    combinations = np.array(list(product(range(k), repeat=n*k+1)))
    x0 = combinations[:, 0]
    fs = np.tile(np.arange(K), (len(x0), n, 1))
    fs[:, :, :k] = combinations[:, 1:].reshape(-1, n, k)
    init = starts(p, len(x0))
    assert tour.verify(p, tour.items_of(x0, fs), init, x0, fs)
