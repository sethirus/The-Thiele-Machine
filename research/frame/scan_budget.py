"""Find an OR scan under an integer pile-product budget, for small W and r.

    python3 research/frame/scan_budget.py 2 2 2 2

Arguments are width, passes, length, maximum product (2 to the power
of the bill). Each printed column contains a pair of packets, for zero
and one. Each packet contains one transition table per pass.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import permutations, product
from math import prod
import json


def columns(width, passes, budget):
    # Discard over-budget pairs before taking their product across passes.
    states = range(width)
    tables = tuple(permutations(states) if budget == 1 else product(states, repeat=width))
    piles = {t: max(t.count(q) for q in t) for t in tables}
    visits = [(max(piles[a], piles[d]), a, d) for a in tables for d in tables
              if max(piles[a], piles[d]) <= budget]
    for choices in product(visits, repeat=passes):
        factors, a, d = zip(*choices)
        m = prod(factors)
        if m <= budget:
            yield m, (a, d)


def finish(packet):
    q = 0
    for table in packet:
        q = table[q]
    return q


def follow(packet, next_packet):
    return tuple(tuple(g[i] for i in f) for f, g in zip(packet, next_packet))


def solve(width, passes, length, budget):
    """Return the minimum product and a witness up to budget, or None."""
    if width < 1 or passes < 1 or length < 0 or budget < 0:
        raise ValueError("Use positive width and passes, nonnegative length and product")
    if not budget or (width == 1 and length):
        return None
    if not length:
        return 1, ()
    identity = (tuple(range(width)),) * passes
    options = sorted(columns(width, passes, budget))

    @lru_cache(maxsize=None)
    def search(left, z, others, cap):
        if not left:
            return None if any(finish(z) == finish(u) for u in others) else (1, ())
        best = None
        for m, column in options:
            if m > cap:
                break
            # One bit choice per column, shared by all passes.
            a, d = column
            zero = follow(z, a)
            nonzero = frozenset([follow(z, d)] + [
                follow(u, g) for u in others for g in column])
            # Equal packets remain equal on every common suffix of zeros.
            if zero in nonzero:
                continue
            suffix = search(left - 1, zero, nonzero, cap // m)
            if suffix is not None:
                result, route = suffix
                best = m * result, (column,) + route
                cap = best[0] - 1
        return best

    try:
        return search(length, identity, frozenset(), budget)
    finally:
        search.cache_clear()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for field in ("width", "passes", "length", "budget"):
        parser.add_argument(field, type=int)
    args = parser.parse_args()
    try:
        answer = solve(**vars(args))
    except ValueError as error:
        parser.error(str(error))
    if answer is None:
        print("No schedule within budget")
    else:
        print(json.dumps(dict(product=answer[0], columns=answer[1])))
