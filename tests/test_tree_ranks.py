"""Check the high-list theorem independently using walks and ungrouped tickets."""
from itertools import combinations_with_replacement, product
from random import Random

import pytest

from research.uncomputation.tree_clock_tools.checked.peak_prices import (
    combined, partner, priced_pairs, word,
)


def fits(x, y, supply):
    return all(a + j <= supply or b + i <= supply
               for i, a in enumerate(x, 1) for j, b in enumerate(y, 1))


def high_list(xs):
    return tuple(max(xs[1 + max(j for j, t in enumerate(xs) if t < i):])
                 for i in range(1, xs[-1] + 1))


def schedule(x, y, supply):
    reachable = {(0, 0)}
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            if a + b <= supply and ((i-1, j) in reachable or (i, j-1) in reachable):
                reachable.add((i, j))
    return (len(x)-1, len(y)-1) in reachable


def test_width_counterexamples_come_from_moves():
    def climb(h, n):
        return list(range(h)) + list(range(h, n - 1, -1))

    for s in range(2, 10):
        for n in range(1, s):
            for m in range(1, s - n + 1):
                for k in range(n):
                    x, y = climb(s, n), climb(s-k, m)
                    p, q = high_list(x), high_list(y)
                    assert fits(p[:k], q[:k], s)
                    assert not fits(p, q, s)
                    assert not schedule(x, y, s)
                    extra = min(m, n-k)
                    assert not schedule(x, y, s+extra-1)
                    assert schedule(x, y, s+extra)


def test_discount_is_a_real_concession():
    xs = [0, 1, 2, 3, 2]
    p = high_list(xs)
    assert p == (3, 3)
    assert not schedule(xs, xs, 4)
    assert schedule(xs, xs, 5)
    with pytest.raises(ValueError, match="discounted"):
        word(p, 4, 1)
    assert fits((3, 2), (3, 2), 4)
    assert word((3, 2), 4, 1) == (0,)


def test_partner_both_ways():
    assert word((11, 11, 8), 11, 3) == word((10, 10, 7), 10, 3) == (3, 3, 0)
    assert partner((3, 3, 0)) == (1, 1, 1)
    for k in range(5):
        words = [x[::-1] for x in combinations_with_replacement(range(k+1), k)]
        for x in words:
            limit = partner(x)
            assert limit in words
            assert partner(limit) == x
            for y in words:
                assert fits(x, y, k) == all(b <= a for a, b in zip(limit, y))


def test_keep_both_trips_on_one_card():
    # The single fast ticket uses all five places. It cannot return.
    # Mixing cards would buy 1+3 where the true minimum is 3+3.
    cards = [[((5,), 1), ((3,), 7)], [((3,), 3)]]
    assert priced_pairs(cards, 5, 2)[1][(2, 0), (1, 0)] == 8
    assert min(priced_pairs(cards, 5, 2)[1].values()) == 6
    with pytest.raises(ValueError, match="change size"):
        priced_pairs([[((2,), 1), ((2, 2), 2)]], 5, 2)


def full_cost(cards, s):
    pairs = [(a, b, t+u) for card in cards for (a, t), (b, u) in product(card, repeat=2)
             if a[0] <= s and b[0] < s]
    results = [None] * ((s-1)//2)
    for (a, b, t), (c, d, u) in product(pairs, repeat=2):
        if len(a) + len(c) >= s or not fits(a, c, s) or not fits(b, d, s-1):
            continue
        i = min(len(a), len(c))-1
        if results[i] is None or t+u+1 < results[i]:
            results[i] = t+u+1
    return tuple(results)


def test_compare_with_all_ticket_quadruples():
    rng = Random(127)
    for s in range(3, 9):
        for k in range(min(s, 5)):
            cards = []
            for _ in range(10):
                n = rng.randrange(1, s)
                card = []
                for _ in range(3):
                    p = sorted((rng.randint(n, s) for _ in range(min(n, k))), reverse=True)
                    card.append((tuple(p + [n] * (n - len(p))), rng.randrange(50)))
                cards.append(card)
            assert combined(cards, s, k) == full_cost(cards, s)


def test_one_extra_place_is_not_always_enough():
    x = [0, 1, 2, 3, 4, 5, 6, 5, 4, 3]
    y = [0, 1, 2, 3, 4, 5, 4, 3]
    assert fits(high_list(x)[:1], high_list(y)[:1], 6)
    assert not schedule(x, y, 7)
    assert schedule(x, y, 8)


def test_all_short_unit_walks_with_restarts():
    def walks(prefix, length, limit):
        if prefix[-1]:
            yield prefix, high_list(prefix)
        if length:
            for nxt in (prefix[-1]-1, prefix[-1]+1):
                if 0 <= nxt <= limit:
                    yield from walks(prefix + [nxt], length-1, limit)

    for s in range(2, 5):
        paths = list(walks([0], 6, s))
        for (x, p), (y, q) in product(paths, repeat=2):
            n, m = len(p), len(q)
            if m > n or n + m > s:
                continue
            assert schedule(x, y, s) == fits(p, q, s)
            for k in range(n):
                if fits(p[:k], q[:k], s):
                    assert schedule(x, y, s+min(m, n-k))


def test_same_visible_data_different_room():
    for s in range(2, 10):
        for n in range(1, s):
            for m in range(1, min(n, s-n)+1):
                for k in range(n):
                    x = [0] + [1, 0]*(n-k) + list(range(1, s+1)) + list(range(s-1, n-1, -1))
                    z = list(range(s+1)) + list(range(s-1, k-1, -1)) + list(range(k+1, n+1))
                    y = list(range(s-k+1)) + list(range(s-k-1, m-1, -1))
                    assert len(x) == len(z)
                    assert x[-1] == z[-1] == n and y[-1] == m
                    assert high_list(x)[:k] == high_list(z)[:k]
                    assert schedule(z, y, s)
                    need = s + min(m, n-k)
                    assert not schedule(x, y, need-1)
                    assert schedule(x, y, need)
                    if (s, n, m, k) == (6, 3, 3, 1):
                        assert (len(x)-1, len(y)-1, need) == (13, 7, 8)


def test_rounded_slip_survives_either_trip():
    """Compare the restored list with the actual peaks after every small walk."""
    for stock in range(2, 10):
        for width in range(1, stock):
            floor = stock - 1 - width

            def restored(load, raw):
                return tuple(raw[i] if i < len(raw) and raw[i] > floor else load
                             for i in range(load))

            seen = {()}
            for _ in range(12):
                layer = set()
                for peaks in seen:
                    n = len(peaks)
                    raw = tuple(max(floor, x) for x in peaks[:width])
                    old = restored(n, raw)
                    for supply in (stock, stock-1):
                        if n > supply:
                            continue
                        assert (max(old, default=0) <= supply) == (max(peaks, default=0) <= supply)
                        if max(old, default=0) <= supply:
                            assert word(old, supply, width) == tuple(
                                max(0, x + width - supply) for x in peaks[:width]
                            ) + (0,) * max(0, width-n)
                    for m in (n-1, n+1):
                        if not 0 <= m <= stock:
                            continue
                        actual = tuple(max(x, m) for x in (peaks + (0,))[:m])
                        layer.add(actual)
                        updated = tuple(max(x, floor, m) for x in (raw + (0,))[:min(m, width)])
                        assert updated == tuple(max(floor, x) for x in actual[:width])
                        assert all(y <= max(m, x) for x, y in
                                   zip(old + (0,), restored(m, updated)))
                seen = layer


def test_load_dependent_clipping():
    """Compare rectangular tests with every two-level conflict on small slips."""
    for stock in range(3, 8):
        for supply in (stock, stock - 1):
            for width in range(1, stock):
                def tickets(n):
                    k = min(n, width)
                    depth = min(width, stock - 1 - n)
                    for peaks in combinations_with_replacement(range(n, supply + 1), k):
                        full = peaks[::-1] + (n,) * (n - k)
                        clipped = [max(0, p + depth - supply) for p in full[:k]]
                        yield full, clipped, depth

                for n in range(1, stock - 1):
                    for m in range(1, stock - n):
                        for (p, u, a), (q, v, b) in product(tickets(n), tickets(m)):
                            ok = all(x + j <= a or y + i <= b
                                     for i, x in enumerate(u, 1)
                                     for j, y in enumerate(v, 1))
                            assert fits(p, q, supply) == ok
