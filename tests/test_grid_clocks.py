"""Cross-check the wide table claims with actual sites and graph orders."""
import itertools
import random

import pytest

from research.uncomputation.decomposition.graphs import grid_clock as gc


def test_two_endpoints():
    text = gc.search(small=True)
    assert gc.verify(text, small=True) == 24
    lines = text.splitlines()
    for bad in (lines[:-1], lines + lines[:1],
                [*lines[:1], lines[1].replace(" 9 5 ", " 8 5 "), *lines[2:]],
                [*lines[:-1], lines[-1].rsplit(" ", 1)[0]]):
        with pytest.raises(ValueError):
            gc.verify("\n".join(bad), small=True)


def fastest(graph, order):
    """Free a place only at capacity and only by lifting a finished site."""
    required = [set().union(*(graph[v] for v in order[i:])) for i in range(len(order))]
    minimum = 1 + max(len(set(order[:i]) & req) for i, req in enumerate(required))
    for stock in range(minimum, len(order)+1):
        held = set()
        ticks = 0
        for v, req in zip(order, required, strict=True):
            if len(held) == stock:
                held.remove(min(held - req))
                ticks += 1
            assert graph[v] <= held and v not in held
            held.add(v)
            assert len(held) <= stock
            ticks += 1
        assert order[-1] in held and len(held) == stock
        assert ticks == 2*len(order)-stock
    return minimum


def test_every_stock_at_or_above_first_fast_play():
    for h in range(1, 7):
        triangle = gc.table(h+1, True)
        square = gc.table(h+1, False)
        tree = {v: {2*v, 2*v+1} if v < 2**h else set() for v in range(1, 2**(h+1))}
        def post(v):
            if tree[v]:
                yield from post(2*v)
                yield from post(2*v+1)
            yield v
        for graph, order in ((triangle, tuple(triangle)), (square, tuple(square)),
                             (tree, tuple(post(1)))):
            assert fastest(graph, order) == h+2


def test_all_orders_of_the_forty_chapter_graphs():
    rng = random.Random(22)
    counts = []
    for _ in range(40):
        n = rng.randint(4, 8)
        graph = {v: set(rng.sample(range(v), rng.randint(0, min(2, v)))) for v in range(n)}
        need = {n-1}
        for i in reversed(range(n)):
            if i in need:
                need |= graph[i]
        counts.append(sum(1 for w in itertools.permutations(need)
                          if all(graph[v] <= set(w[:j]) for j, v in enumerate(w))
                          and fastest(graph, w)))
    assert min(counts) >= 1
