"""Small desks only. Exact row enumeration and cyclic minimal polynomials.

Use growth(desk) with a validated research.frame.button_room.Desk. SymPy
is an optional dependency of the research note, never a proof oracle.
"""
from itertools import product

import sympy as sp


def cyclic_polynomial(matrix, variable):
    """Least monic polynomial annihilating ones under this rational matrix."""
    n = matrix.rows
    columns = [sp.ones(n, 1)]
    for _ in range(n):
        columns.append(matrix * columns[-1])
    reduced, pivots = sp.Matrix.hstack(*columns).rref()
    j = next(i for i in range(n + 1) if i not in pivots)
    # First j columns are independent. Later pivots do not enter the relation.
    coeffs = [reduced[i, j] for i in range(j)]
    if columns[j] != sum((q * v for q, v in zip(coeffs, columns)), sp.zeros(n, 1)):
        raise ArithmeticError("Cyclic recurrence failed")
    return sp.Poly.from_list([1] + [-q for q in reversed(coeffs)], variable, domain=sp.QQ)


def _maximal(options):
    return tuple(sorted(r for r in options if not any(
        r != s and all(i <= j for i, j in zip(r, s)) for s in options)))


def _partition(rows, start):
    # Split only. At a fixed point, equal entries remain equal on every
    # rounded step, since they have identical lists of aggregate offers.
    colors = tuple(map(int, start))
    while True:
        blocks = [[x for x, c in enumerate(colors) if c == color]
                  for color in sorted(set(colors))]
        signatures = {}
        refined = []
        offers = []
        for c, choices in zip(colors, rows):
            grouped = _maximal({tuple(sum(r[x] for x in block) for block in blocks)
                                for r in choices})
            signature = (c, grouped)
            if signature not in signatures:
                signatures[signature] = len(signatures)
                offers.append(grouped)
            refined.append(signatures[signature])
        if tuple(refined) == colors:
            return offers
        colors = tuple(refined)


def growth(desk):
    """Return (exact base, degree) with no supplied guess or fitted sample."""
    states = set(desk.starts)
    frontier = list(states)
    while frontier:
        x = frontier.pop()
        for button in desk.buttons:
            y = button[x]
            if y not in states:
                states.add(y)
                frontier.append(y)
    states = sorted(states)
    rows = []
    for y in states:
        options = {tuple(int(x == y) for x in states)}
        for button, limit in zip(desk.buttons, desk.tickets):
            options.add(tuple(sp.Rational(int(button[x] == y), limit) for x in states))
        # A row that is always dominated on nonnegative vectors can be
        # omitted. At least one maximal option remains at every destination.
        rows.append(_maximal(options))
    rows = _partition(rows, [x in desk.starts for x in states])
    b = sp.Symbol("b")
    common = sp.Poly(1, b, domain=sp.QQ)
    for choice in product(*rows):
        common = common.lcm(cyclic_polynomial(sp.Matrix(choice), b))
    # Real roots are in increasing order, with multiplicity after cancellation.
    root, multiplicity = common.real_roots(multiple=False)[-1]
    return root, multiplicity - 1
