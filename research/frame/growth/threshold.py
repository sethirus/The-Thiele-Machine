"""Exact small-table test of DeskThreshold.finite. Elimination can be exponential."""
from fractions import Fraction


def inequalities(desk, base):
    """Yield (coefficients, rhs) for coefficients dot v >= rhs, in proof order."""
    if type(base) not in (int, Fraction) or base <= 1:
        raise ValueError("Use an exact rational base strictly above one")
    for row in desk.rows(desk.n):
        pass
    for y in range(desk.n):
        yield tuple(int(x == y) for x in range(desk.n)), row[y]
    for button, tickets in zip(desk.buttons, desk.tickets):
        for y in range(desk.n):
            yield tuple(tickets * base * (x == y) - (button[x] == y)
                        for x in range(desk.n)), tickets * row[y]


def check(desk, base, answer):
    """Verify either a feasible vector or nonnegative weights proving 0 >= 1."""
    below, values = answer
    rows = list(inequalities(desk, base))
    if type(below) is not bool or any(type(x) not in (int, Fraction) for x in values):
        raise ValueError("Expected exact certificate")
    if below:
        if len(values) == desk.n and all(
                sum(a * x for a, x in zip(coeff, values)) >= rhs for coeff, rhs in rows):
            return True
    elif len(values) == len(rows) and min(values) >= 0:
        if all(sum(w * r[i] for w, (r, _) in zip(values, rows)) == 0
               for i in range(desk.n)) and sum(w * b for w, (_, b) in zip(values, rows)) == 1:
            return False
    raise ValueError("Invalid threshold certificate")


def solve(desk, base):
    """Return (strictly below, certificate). Refuse inexact answers at equality."""
    initial = list(inequalities(desk, base))
    # Each row remembers the combination of original rows that proves it.
    rows = [(a, b, tuple(int(i == j) for j in range(len(initial))))
            for i, (a, b) in enumerate(initial)]
    stack = []
    for col in range(desk.n):
        lower = [r for r in rows if r[0][col] > 0]
        upper = [r for r in rows if r[0][col] < 0]
        stack.append(lower)
        keep = {a: (b, proof) for a, b, proof in rows if not a[col]}
        for a, b, u in lower:
            for c, d, v in upper:
                # Multiply by positive factors, retaining the original inequality direction.
                i, j = -c[col], a[col]
                vec = tuple(i*x + j*y for x, y in zip(a, c))
                rhs = i*b + j*d
                if not any(vec) and not rhs:
                    continue
                if vec in keep and rhs <= keep[vec][0]:
                    continue
                proof = tuple(i*x + j*y for x, y in zip(u, v))
                if not any(vec):
                    answer = False, tuple(Fraction(w, rhs) for w in proof)
                    check(desk, base, answer)
                    return answer
                keep[vec] = rhs, proof
        rows = [(a, b, p) for a, (b, p) in keep.items()]
    point = [0] * desk.n
    for col in reversed(range(desk.n)):
        # The original nonnegative lower bound survives until its variable is removed.
        point[col] = max(Fraction(b - sum(x*y for x, y in zip(a, point)), a[col])
                         for a, b, _ in stack[col])
    answer = True, tuple(point)
    check(desk, base, answer)
    return answer
