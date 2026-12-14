"""Group discounted tickets without separating two trips on the same card."""
from functools import lru_cache
from itertools import combinations_with_replacement, product


def word(highs, supply, width):
    """Clip a validated discounted slip and right-pad short slips."""
    n = len(highs)
    if not 0 <= width <= supply or n > supply:
        raise ValueError("impossible width or finish")
    if (any(h < n or h > supply for h in highs)
            or any(x < y for x, y in zip(highs, highs[1:]))
            or any(h != n for h in highs[width:])):
        raise ValueError("expected decreasing, already discounted highs")
    return tuple(max(0, h - (supply - width))
                 for h in (highs + (0,) * width)[:width])


def partner(x):
    """Coordinatewise largest partner of x (Ranks.maximum_partner)."""
    k = len(x)
    return tuple(k - sum(a + j > k for a in x) for j in range(1, k + 1))


def priced_pairs(cards, stock, width):
    """Each iterable element contains only the offers of ONE marked card."""
    @lru_cache(maxsize=65536)
    def clipped(highs, limit):
        return word(highs, limit, width)

    if not 0 <= width < stock:
        raise ValueError("the return trip has one fewer place")
    prices = [{} for _ in range(stock - 1)]
    for tickets in cards:
        out, back = {}, {}
        n = None
        for p, t in tickets:
            if not p or t < 0:
                raise ValueError("a marked board needs a root and a nonnegative time")
            if n is None:
                n = len(p)
            if len(p) != n:
                raise ValueError("a card cannot change size")
            u = clipped(p, stock)
            out[u] = min(t, out.get(u, t))
            if p[0] < stock:
                v = clipped(p, stock - 1)
                back[v] = min(t, back.get(v, t))
        # One space each for the opposite branch root and the parent.
        if n is None or n > stock - 2:
            continue
        for (u, a), (v, b) in product(out.items(), back.items()):
            d = prices[n]
            d[u, v] = min(a + b, d.get((u, v), a + b))
    return prices


def combined(cards, stock, width):
    """Minimum including the top, indexed by the smaller final branch load."""
    prices = priced_pairs(cards, stock, width)
    if width > 4:
        raise ValueError("this small-table checker is for widths through four")
    words = [xs[::-1] for xs in combinations_with_replacement(range(width + 1), width)]
    index = {p: i for i, p in enumerate(words)}
    # Ascending by sum ensures every smaller immediate predecessor has
    # already been processed. Drop one entry without breaking the order.
    edges = []
    for y in sorted(words, key=sum):
        for i, value in enumerate(y):
            if value and (i + 1 == width or y[i + 1] < value):
                x = y[:i] + (value - 1,) + y[i + 1:]
                edges.append((index[x], index[y]))
    allowed = {x: index[partner(x)] for x in words}
    best = []
    infinity = float("inf")
    for d in prices:
        matrix = [[d.get((x, y), infinity) for y in words] for x in words]
        # Relax the outward allowance, then independently the return allowance.
        for lo, hi in edges:
            for j in range(len(words)):
                matrix[hi][j] = min(matrix[hi][j], matrix[lo][j])
        for lo, hi in edges:
            for row in matrix:
                row[hi] = min(row[hi], row[lo])
        best.append(matrix)

    result = []
    for n in range(1, (stock - 1) // 2 + 1):
        score = min((cost + 1 + best[m][allowed[x]][allowed[y]]
                     for m in range(n, stock - n)
                     for (x, y), cost in prices[n].items()), default=infinity)
        result.append(None if score == infinity else score)
    return tuple(result)
