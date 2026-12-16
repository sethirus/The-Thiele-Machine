"""Finite wheel tests and worst-case preparations for claims 92f–h."""
from fractions import Fraction
from itertools import product
from math import gcd
from typing import NamedTuple

if __package__:
    from .button_room import Desk, example
else:
    from button_room import Desk, example


def _solve(rows, n):
    """Eliminate the last coordinate from exact constraints a.x >= b.

    Intended for small tables. Pairing upper and lower bounds can grow
    exponentially. Return one rational solution or None.
    """
    if not n:
        return [] if all(b <= 0 for _, b in rows) else None
    lower, upper, reduced = [], [], set()
    for a, b in rows:
        c = a[-1]
        if c == 0:
            reduced.add((a[:-1], b))
        else:
            # x_last >= (b - prefix.x) / c, with inequality reversed for c < 0.
            (lower if c > 0 else upper).append(
                (tuple(Fraction(v, c) for v in a[:-1]), Fraction(b, c))
            )
    for p, low in lower:
        for q, high in upper:
            reduced.add((tuple(i - j for i, j in zip(p, q)), low - high))
    prefix = _solve(reduced, n - 1)
    if prefix is None:
        return None
    # The initial nonnegativity constraints survive all earlier eliminations.
    last = max(b - sum(c*x for c, x in zip(a, prefix)) for a, b in lower)
    return prefix + [last]


def reserve(desk):
    """Integer wheel counts for indefinite use, or None if no finite wheel works."""
    states = range(desk.n)
    rows = {(tuple(int(i == j) for i in states), int(j in desk.starts)) for j in states}
    for button, k in zip(desk.buttons, desk.tickets):
        for y in states:
            rows.add((tuple(k*(x == y) - (button[x] == y) for x in states), 0))
    solution = _solve(rows, desk.n)
    if solution is None:
        return None
    scale = 1
    for x in solution:
        scale *= x.denominator // gcd(scale, x.denominator)
    result = tuple(int(scale*x) for x in solution)
    if desk.step(result) != result or any(result[x] < 1 for x in desk.starts):
        raise ValueError("Failed to reconstruct a reserve")
    return result


def uniform(desk, k):
    return Desk(desk.n, desk.starts, desk.buttons, (k,) * len(desk.buttons))


def ticket_count(desk, presses, width):
    """Least common cap, replacing any original per-button ticket counts."""
    if type(width) is not int or width < 1:
        raise ValueError("The wheel must be nonempty")
    if type(presses) is not int or presses < 0:
        raise ValueError("Expected a nonnegative deadline")
    low, high = 1, desk.n
    while low < high:
        mid = (low+high)//2
        if uniform(desk, mid).minimum(presses) <= width:
            high = mid
        else:
            low = mid+1
    return low


class Hat(NamedTuple):
    button: int
    output: tuple
    # Each member names its initial label and sequence of preparation buttons.
    preparations: dict


def worst_hat(desk, presses, width):
    """Construct an optimal wiring and a worst preparation for one press.

    Returns (minimum uniform ticket count, wiring, hat). The hat is None when
    no press can occur. Materializes all settings of the requested wheel.
    """
    k = ticket_count(desk, presses, width)
    required, wires = uniform(desk, k).wire(presses)
    for table in wires:
        for x, j in product(range(desk.n), range(required, width)):
            table[x, j] = (x, j, 0)
    if not presses or not wires:
        return k, wires, None
    paths = {(s, 0): (s, ()) for s in sorted(desk.starts)}
    layer = list(paths)
    for _ in range(presses-1):
        new = []
        for p in layer:
            start, word = paths[p]
            for a, table in enumerate(wires):
                dest = table[p][:2]
                if dest not in paths:
                    paths[dest] = (start, word+(a,))
                    new.append(dest)
        if not new:
            break
        layer = new
    for a, table in enumerate(wires):
        groups = {}
        for p in paths:
            z = table[p][:2]
            group = groups.setdefault(z, {})
            group[p] = paths[p]
            if len(group) == k:
                return k, wires, Hat(a, z, group)
    raise ValueError("No reachable pile attained the first fitting ticket count")


if __name__ == "__main__":
    for name, d in (("First", example(False, 2)), ("Second", example(True, 2))):
        k, _, hat = worst_hat(d, 10, 21)
        print(name, "desk. Forever at two tickets:", reserve(d))
        print("Ten presses, 21 settings. Least tickets:", k)
        print("Use equal weights on these preparations:", hat)
