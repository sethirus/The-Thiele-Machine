"""Check every printed full-pace price by backward induction, including heights 7 and 8."""
from functools import lru_cache
from itertools import product

PRICES = {
    2: (0,), 3: (1, 0), 4: (5, 2, 0),
    5: (13, 9, 5, 3, 2, 1, 0),
    6: (27, 20, 14, 11, 9, 8, 7, 5, 3, 1, 0),
    7: (54, 41, 32, 29, 26), 8: (103,),
}


def solve(h, slots, separate=False):
    # Expand one head. Either a child supplies a waiting head or the
    # current group includes its root and recursively exposes its fringe.
    @lru_cache(None)
    def cuts(k):
        if k == 0:
            return {(1, ())}
        child = cuts(k-1).copy()
        if k > 1:
            child.add((0, (k-1,)))
        return {(1+a+b, tuple(sorted(x+y))) for (a,x),(b,y) in product(child, repeat=2)
                if 1+a+b+len(x)+len(y) <= slots}

    dead = 1 << (h+2)

    @lru_cache(None)
    def price(forest, old):
        if not forest:
            return 0 if not old else dead
        best = dead
        for k in set(forest):
            rest = list(forest)
            rest.remove(k)
            for used, edge in cuts(k):
                prev = tuple(sorted((*rest, *edge)))
                for u in range(max(0, old-len(edge)), min(old, slots-used-len(prev))+1):
                    best = min(best, price(prev, u)+len(edge)+u-old)
        return best

    if separate:
        # For a zero-mark schedule finishing one side before the other,
        # the split is exactly after the first child root placement and
        # all lifts already possible there. See completion_pass.md.
        return any(price((h-1,), g) == 0 and solve(h-1, slots-1-g) == 0
                   for g in range(slots-1))
    return min((price((h,), g) for g in range(slots)), default=dead)


def replay():
    for h, row in PRICES.items():
        if h <= 6:
            first = next(s for s in range(1, 2**(h+1)) if s*(s+1)//2 >= 2**(h+1)-1)
            if first != (4, 5, 8, 11, 16)[h-2]:
                raise ValueError("Incorrect counting floor")
        for s, want in enumerate(row, h+2):
            got = solve(h, s)
            if got != want or s*(s+1)//2+(s-1)*got < 2**(h+1)-1:
                raise ValueError(f"Tree {h}, stock {s}: expected {want}, got {got}")
    if solve(4, 8, separate=True):
        raise ValueError("A consecutive zero-mark play fits")
    print("X:thiele_machine_math_spec:spec:tree-pace-reading")


if __name__ == "__main__":
    replay()
