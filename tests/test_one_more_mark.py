"""Independent finite comparison at all deadlines. Heap root is the low bit."""
from itertools import product
from math import inf


def list_prices(height, capacity, tour=False):
    """Keep only the first time each board improves its best bill.

    In a tour the second coordinate records whether the parent could be placed.
    The visit and return both have one place held out. A turn needs another.
    """
    if capacity <= 0:
        return {}
    size = 2**(height + 1) - 1
    sites = [(1 << (i-1), 3 << (2*i-1) if 2*i <= size else 0)
             for i in range(1, size+1)]
    best = {(0, False): 0}
    frontier = best.copy()
    tick, curve = 0, {}
    while frontier:
        following = {}
        for (board, seen), fee in frontier.items():
            if (board, seen) == ((0, True) if tour else (1, False)):
                curve[tick] = fee
            for bit, need in sites:
                paid = (board & need) != need
                if not board & bit and (paid or board.bit_count() == capacity):
                    continue
                after = board ^ bit
                turn = tour and bool(after & 1) and after.bit_count() < capacity
                state = (after, seen or turn)
                price = fee + int(paid)
                if price < best.get(state, inf):
                    best[state] = following[state] = price
        tick += 1
        frontier = following
    return curve


def split_prices(height, stock):
    # A paid removal needs a nonleaf child whose inputs are gone.
    if height < 2:
        return {}
    clean = list_prices(height-1, stock)
    tour = list_prices(height-1, stock-1, tour=True)
    curve = {}
    for (t, a), (u, b) in product(clean.items(), tour.items()):
        tick = t + u + 2
        curve[tick] = min(curve.get(tick, inf), a + b + 1)
    return curve


def test_both_inequalities_through_every_change_of_either_bill():
    for height in (2, 3):
        for stock in range(1, 2**(height+1) + 1):
            full, split = list_prices(height, stock), split_prices(height, stock)
            p = q = inf
            for tick in sorted(full.keys() | split.keys()):
                p = min(p, full.get(tick, inf))
                q = min(q, split.get(tick, inf))
                assert p <= q <= p + 1, (height, stock, tick, p, q)
                if p == 0:
                    assert q == 1
            assert (p < inf) == (q < inf) == (stock >= height+2)


def test_zero_is_a_real_exception_and_leaves_are_free():
    assert list_prices(1, 3) == {5: 0}
    assert split_prices(1, 3) == {}
    assert list_prices(2, 7) == {13: 0}
    assert split_prices(2, 7)[13] == 1
    assert list_prices(3, 6)[53] == 0
    assert min(c for t, c in split_prices(3, 6).items() if t <= 53) == 1
