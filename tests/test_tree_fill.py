"""Compare unrestricted shortest paths with independent place-once walks."""
from collections import deque

import pytest


def children(n, v):
    return 6 << (2*v) if 2*v+2 < n else 0


def distances(n):
    """Group shortest paths by the room allowed, without cutting at the root."""
    for room in range(1, n+1):
        dist = {0: 0}
        todo = deque([0])
        while todo:
            b = todo.popleft()
            for v in range(n):
                if children(n, v) & ~b:
                    continue
                after = b ^ (1 << v)
                if after not in dist and after.bit_count() <= room:
                    todo.append(after)
                    dist[after] = dist[b]+1
        yield room, min((d for b, d in dist.items() if b & 1), default=None), dist.get(1)


def visit(n, two_roots):
    """Least peak using first placements and final lifts. Index by held AND used."""
    target = {1, 2} if two_roots and n > 1 else set() if two_roots else {0}
    sites = set(range(int(two_roots), n))
    states = {(frozenset(), frozenset()): 0}
    best = n+1
    while states:
        layer = {}
        for (down, used), peak in states.items():
            if target <= down:
                assert sites == used
                best = min(best, peak)
                continue
            for v in sites:
                if v in used and v not in down:
                    continue
                if 2*v+2 < n and not {2*v+1, 2*v+2} <= down:
                    continue
                # The sole placement cannot be undone before its parent uses it.
                if v in down and (v in target or (v-1)//2 not in used):
                    continue
                new = down ^ {v}
                key = new, used | {v}
                layer[key] = min(layer.get(key, n+1), max(peak, len(new)))
        states = layer
    return best


@pytest.mark.parametrize("n,first,both", [(1, 1, 0), (3, 3, 2), (7, 4, 4), (15, 6, 6)])
def test_exact_conditions(n, first, both):
    assert (visit(n, False), visit(n, True)) == (first, both)
    for room, reach, clean in distances(n):
        assert (reach == 2*n-room) == (room >= first)
        assert (clean == 4*n-1-2*room) == (room >= both+1)
        assert reach is None or reach >= 2*n-room
        assert clean is None or clean >= 4*n-1-2*room


def test_budget_can_hold_while_peak_increases():
    def check(moves):
        board = peak = 0
        for v in moves:
            assert not children(7, v) & ~board
            board ^= 1 << v
            peak = max(peak, board.bit_count())
        return peak, board

    assert check([3, 4, 1, 3, 5, 6, 2, 0]) == (6, 127-8)
    assert check([3, 4, 1, 5, 6, 2, 0]) == (7, 127)
