"""Build place-once schedules. The search restricts each child to a block."""
from functools import lru_cache


@lru_cache(None)
def options(height, stock):
    """For each load passed to the parent, keep the cheapest construction."""
    if stock < 1:
        return {}
    if not height:
        return {1: (0, None)}
    result = {}
    for i, (a, left) in options(height - 1, stock).items():
        for j, (b, right) in options(height - 1, stock - i).items():
            load = 1 + i + j
            if load > stock:
                continue
            for close in (False, True):
                kept = 1 if close else load
                price = a + b + close
                if kept not in result or price < result[kept][0]:
                    result[kept] = price, (close, left, right)
    return result


def moves(v, plan):
    """Return the moves so far and the order for lifting what remains."""
    if plan is None:
        return [v], [v]
    closed, left, right = plan
    a, x = moves(2*v, left)
    b, y = moves(2*v+1, right)
    put = a + b + [v]
    # A closed branch passes just its root. Its later lift costs one
    # mark, already charged by options. The final root stays down.
    if closed:
        return put + x + y, [v]
    return put, [v] + x + y


def clean(height, stock):
    if not height:
        return (0, [1]) if stock >= 1 else None
    roots = [p for load, p in options(height, stock).items() if load > 1]
    if not roots:
        return None
    spent, plan = min(roots, key=lambda p: p[0])
    first, after = moves(1, plan)
    return spent, first + after[1:]


if __name__ == "__main__":
    for h, s in [(7, 15), (8, 16)]:
        m, play = clean(h, s)
        print(f"Height {h}, {s} places, {m} paid lifts, {len(play)} moves")
        print(*play)
