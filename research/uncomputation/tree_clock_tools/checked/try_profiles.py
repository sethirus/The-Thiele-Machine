"""Explore a tighter lower certificate. Only the independent Coq checker certifies a result.

Pair two child cards at the fork below the root. Don't group those pairs
again. Instead carry each possible load profile to the point at which the
root is placed. Compare the profiles by the test proved in Weave.v.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import product

if __package__:
    from .make_bounds import combine, leaf_cards
else:
    from make_bounds import combine, leaf_cards


@lru_cache(None)
def extend(profile, load):
    """Largest loads since the last dip below 1, 2, ... up to current load."""
    if load < len(profile):
        return profile[:load]
    if load != len(profile) + 1:
        raise ValueError("each step must add or remove one penny")
    return tuple(max(x, load) for x in profile) + (load,)


def dominates(p, q):
    return len(p) <= len(q) and all(a <= b for a, b in zip(p, q))


def fits(p, q, cap):
    return all(a+j <= cap or b+i <= cap
               for i, a in enumerate(p, 1) for j, b in enumerate(q, 1))


def step(graph, b, i, j):
    if graph[i][1] and graph[j][1]:
        yield not b, i, j
    for u in graph[i][2]:
        yield b, min(u, j), max(u, j)
    if i != j:
        for u in graph[j][2]:
            yield b, min(u, i), max(u, i)



def branch_paths(graph, cap):
    """Enumerate paths in one of the two branches at the final fork.

    The two grandchildren can exchange places. A second visit to empty
    can be dropped. Thus the first profile entry is the whole walk's peak.
    """
    start = (False, 1, 1)
    layers = {start: {(): 0}}
    queue = deque([(start, ())])

    while queue:
        state, p = queue.popleft()
        t = layers[state].get(p)
        if t is None:
            continue
        for other in step(graph, *state):
            b, i, j = other
            count = b + graph[i][0] + graph[j][0]
            if count > cap or not count:
                continue
            q = extend(p, count)
            row = layers.setdefault(other, {})
            if q in row or any(dominates(x, q) for x in row):
                continue
            for x in [x for x, d in row.items() if d == t+1 and dominates(q, x)]:
                del row[x]
            row[q] = t+1
            queue.append((other, q))
    return layers


def routes(graph, cap):
    for (b, _, _), row in branch_paths(graph, cap).items():
        if b:
            yield row


def candidates(rows, cap):
    """Pair forward and reversed routes on a common endpoint only."""
    visit, alone = {}, {}
    for row in rows:
        for p, d in row.items():
            if len(p) >= cap:
                continue
            visit[p, ()] = min(d, visit.get((p, ()), d))
            for q, e in row.items():
                if q[0] >= cap:
                    continue
                alone[p, q] = min(d+e, alone.get((p, q), d+e))
    return visit, alone


def cheapest(pairs, cap):
    # Forget endpoint identity only after the two halves have been joined.
    # Two branches need independent places for both child roots and a spare.
    by_size = defaultdict(list)
    for (p, q), t in pairs.items():
        by_size[len(p)].append((t, p, q))
    for group in by_size.values():
        group.sort()
    best = None
    for i, j in product(by_size, repeat=2):
        if i > j or i+j >= cap:
            continue
        for t, p, q in by_size[i]:
            if best is not None and t + by_size[j][0][0] + 1 >= best:
                break
            for u, x, y in by_size[j]:
                total = t + u + 1
                if best is not None and total >= best:
                    break
                if fits(p, x, cap) and fits(q, y, cap-1):
                    best = total
                    break
    return best


def explore(height, cap):
    if height < 2 or cap < 1:
        raise ValueError('height must be at least two and stock positive')
    graph = leaf_cards()
    for _ in range(height - 2):
        graph, _, _ = combine(graph, cap, cap)
    return tuple(cheapest(pairs, cap) for pairs in candidates(routes(graph, cap), cap))


if __name__ == '__main__':
    import sys
    print('Candidates only:', explore(*map(int, sys.argv[1:])))
