"""Exact finite checks for Degree.Cert and FixedWheel.test. Standard library."""
from math import comb, gcd


def cutoff(desk, width):
    if type(width) is not int or width <= 0:
        raise ValueError("Expected a positive wheel size")
    return desk.n * width - len(desk.starts) + 1


def verify(desk, columns, base=1):
    """Return (degree, delay, factor) or raise. Zero tail is implicit."""
    if type(base) is not int or base < 1:
        raise ValueError("Expected a positive integer base")
    if not columns or any(len(row) != desk.n or any(type(v) is not int or v < 0 for v in row)
                          for row in columns) or not any(columns[-1]):
        raise ValueError("Invalid columns or zero highest difference")
    if any(not columns[0][x] for x in desk.starts):
        raise ValueError("Does not cover the starts")
    # Reachable states have a simple path of length at most n-1.
    delay = desk.n - 1
    for reached in desk.rows(delay):
        pass
    if any(v and not reached[x] for x, v in enumerate(columns[0])):
        raise ValueError("Unreachable coordinate in starting column")
    for y in range(desk.n):
        choices = [(1, [y])]
        for button, k in zip(desk.buttons, desk.tickets):
            choices.append((k, [x for x, dest in enumerate(button) if dest == y]))
        attained = False
        for k, sources in choices:
            equal = True
            for j, row in enumerate(columns):
                change = columns[j+1][y] if j+1 < len(columns) else 0
                slack = k * base * (row[y] + change) - sum(row[x] for x in sources)
                if slack < 0:
                    raise ValueError(f"Uncovered incoming pile at {y}, difference {j}")
                equal &= slack == 0
            attained |= equal
        if not attained:
            raise ValueError(f"No single tight choice at {y}")
    return len(columns)-1, delay, max(columns[0])


def discover(desk):
    """Seek a polynomial witness using exact discounted policy improvement.

    SymPy is used for discovery only. None is inconclusive.
    """
    import sympy as sp

    u = sp.Symbol("u", positive=True)
    z = 1-u
    for reached in desk.rows(desk.n-1):
        pass
    places = [x for x, v in enumerate(reached) if v]
    n = len(places)
    rows = []
    for y in places:
        options = [tuple(int(x == y) for x in places)]
        for button, k in zip(desk.buttons, desk.tickets):
            options.append(tuple(sp.Rational(int(button[x] == y), k) for x in places))
        rows.append(options)

    def sign(expr):
        # Sign for sufficiently small positive u.
        num, den = sp.cancel(expr).as_numer_denom()
        return int(sp.sign(sp.Poly(num, u).EC() * sp.Poly(den, u).EC()))

    policy = tuple(options[0] for options in rows)
    seen = set()
    while policy not in seen:
        seen.add(policy)
        v = ((sp.eye(n) - z * sp.Matrix(policy)).inv() * sp.ones(n, 1)).applyfunc(sp.cancel)
        if any(sign(value) <= 0 for value in v):
            return None
        improved = list(policy)
        for i, options in enumerate(rows):
            for option in options:
                if sign(sum((x-y)*q for x, y, q in zip(option, improved[i], v))) > 0:
                    improved[i] = option
        if policy == tuple(improved):
            break
        policy = tuple(improved)
    else:
        return None

    # Principal part in u = 1-z gives a polynomial in the press number.
    poles = [value.series(u, 0, 1).removeO().expand() for value in v]
    coeff = [[p.coeff(u, -j) for p in poles] for j in range(1, n+1)]
    while coeff and not any(coeff[-1]):
        coeff.pop()
    if not coeff:
        return None
    scale = sp.ilcm(1, *(q.q for row in coeff for q in row))
    shift = 0
    # Bounded search. An unsuccessful proposal never passes as evidence.
    for _ in range(64):
        vals = []
        for t in range(shift, shift+len(coeff)):
            row = [0] * desk.n
            for j, contributions in enumerate(coeff):
                for x, q in zip(places, contributions):
                    row[x] += int(scale*q)*comb(t+j, j)
            vals.append(row)
        cols = []
        while vals:
            cols.append(tuple(vals[0]))
            vals = [[y-x for x, y in zip(a, b)] for a, b in zip(vals, vals[1:])]
        common = gcd(*(q for row in cols for q in row)) or 1
        cols = tuple(tuple(q//common for q in row) for row in cols)
        try:
            verify(desk, cols)
        except ValueError:
            shift = 2*shift+1
        else:
            return cols
    return None
