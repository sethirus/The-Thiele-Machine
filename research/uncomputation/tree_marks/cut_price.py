"""Minimum paid lifts on a complete tree when each site goes down once.

See cut_price.md for the order of the disjoint cuts. None means impossible.
The bound on the last group also covers a free lift at the turn of a loop.
"""
from functools import cache


def minimum(height, stock, final=None):
    if min(height, stock) < 0:
        raise ValueError("negative height or stock")
    if final is None:
        final = stock
    if not 0 <= final <= stock:
        raise ValueError("last load must fit the stock")
    return _minimum(height, stock, final)


@cache
def _minimum(h, s, end):
    if (2 << h) - 1 <= end:
        return 0
    if h == 0 or s < h + 2 or end < 3:
        return None

    @cache
    def add(i, leaves):
        if 2 * (leaves + i) - 1 <= end:
            return 0
        # Each cut covers a power of two. Even the cheapest binary
        # decomposition needs this many more leaves of the pruned tree.
        if 2 * (leaves.bit_count() + i) - 1 > end:
            return None
        best = None
        for j in range(min(leaves.bit_length() - 1, h - 1, s - i - 2), 0, -1):
            child = _minimum(j, s - i, s - i)
            if child is None or (best is not None and child + 1 >= best):
                continue
            tail = add(i + 1, leaves - (1 << j))
            if tail is not None:
                cost = child + 1 + tail
                if best is None or cost < best:
                    best = cost
        return best

    result = add(0, 1 << h)
    add.cache_clear()
    return result


def crossed(height, stock):
    """Price when the first child must be clean and its lift is charged."""
    if height < 2:
        raise ValueError("the charged child must have positive height")
    if stock < height + 2:
        return None
    left = minimum(height - 1, stock)
    # At the turn there is one less place. Either pay for a clean
    # right root or keep the whole last group and lift that root free.
    paid = minimum(height - 1, stock - 1) + 1
    free = minimum(height - 1, stock - 1, stock - 2)
    return left + 1 + (paid if free is None else min(paid, free))


def compare(last_height, max_stock):
    rows = 0
    for h in range(2, last_height + 1):
        for s in range(h + 2, min(2 << h, max_stock + 1)):
            # MARK-BLOCK only asks about positive budgets.
            a, b = max(1, minimum(h, s)), crossed(h, s)
            if a != b:
                raise ValueError(f"first difference {(h, s, a, b)}")
            rows += 1
    return rows


if __name__ == "__main__":
    for h in (7, 8):
        print(h, [(s, minimum(h, s)) for s in range(14, 17)])
    print(compare(12, 64), "full-speed comparisons")
