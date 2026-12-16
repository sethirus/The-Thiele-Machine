"""Independent examples for the growth note. Requires Python 3 and SymPy.
Optional: pass a path to the repository root to also compare claim 92d's code.
No code from the repository is necessary for the standalone checks.
"""
from itertools import product
from pathlib import Path
import sys

import sympy as sp

if len(sys.argv) > 1:
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    from research.frame.button_room import Desk
else:
    Desk = None

z = sp.Symbol('z')
phi = (1 + sp.sqrt(5))/2
desks = (
    ((2, 2, 2, 3), (3, 3, 2, 3)),
    ((2, 3, 2, 2), (3, 2, 3, 3)),
)


def steps(buttons, tickets, start, limit, hold=True):
    r = tuple(int(i in start) for i in range(len(buttons[0])))
    yield r
    for _ in range(limit):
        def at(y):
            totals = [sum(r[i] for i in range(len(r)) if b[i] == y) for b in buttons]
            return max([r[y] if hold else 0] + [-(-v//k) for v, k in zip(totals, tickets)])
        r = tuple(at(y) for y in range(len(r)))
        yield r


def at_root(poly, root):
    """Order of the zero of a nonzero rational polynomial at a specified root."""
    degree = 0
    assert poly != 0
    while sp.simplify(poly.subs(z, root)) == 0:
        degree += 1
        poly = sp.diff(poly, z)
    return degree


def certify(buttons, tickets, start, rate, degree):
    """Exhaust ALL row policies on the reachable coordinates, including identity."""
    S = set(start)
    while True:
        new = S | {b[i] for b in buttons for i in S}
        if new == S:
            break
        S = new
    S = sorted(S)
    rows = []
    for y in S:
        options = {tuple(int(x == y) for x in S)}
        for b, k in zip(buttons, tickets):
            options.add(tuple(sp.Rational(int(b[x] == y), k) for x in S))
        rows.append(sorted(options))
    # Find every eigenvalue exactly, and compare the largest real root to
    # the hypothesized rate. SymPy returns exact real algebraic numbers.
    pole = count = 0
    seen = set()
    for choice in product(*rows):
        P = sp.Matrix(choice)
        count += 1
        coeffs = tuple(P.charpoly().all_coeffs())
        if coeffs not in seen:
            seen.add(coeffs)
            for v in sp.real_roots(P.charpoly().as_expr()):
                assert sp.simplify(rate-v) >= 0
        denom = (sp.eye(len(S))-z*P).det().expand()
        order = at_root(denom, 1/rate)
        if order <= pole:
            continue
        numer = (sp.eye(len(S))-z*P).adjugate()*sp.ones(len(S), 1)
        pole = max(pole, order - min(at_root(q.expand(), 1/rate) for q in numer))
    assert pole == degree+1, (rate, degree, pole)
    return count


def case(name, buttons, tickets, rate, degree, expected=None, start=None):
    if start is None:
        start = frozenset(range(len(buttons[0])))
    rate = sp.sympify(rate)
    count = certify(buttons, tickets, start, rate, degree)
    data = list(steps(buttons, tickets, start, 80))
    if expected:
        assert [max(r) for r in data] == [expected(t) for t in range(len(data))]
    if Desk:
        m = Desk(len(buttons[0]), start, buttons, tickets)
        assert data == list(m.rows(80))
    print(f"{name:24} {count:3} policies   rate={str(rate):16} degree={degree}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Checks require enabled assertions')
    for a in range(2):
        for k in range(1, 4):
            rate, degree, formula = (
                ((1, 1, lambda t: 2*t+1), (1, 0, lambda t: min(t+1, 2)), (1, 0, lambda t: 1)),
                ((2, 0, lambda t: 2**(t+1)-1), (1, 1, lambda t: t+1), (1, 0, lambda t: 1))
            )[a][k-1]
            case(f"Desk {a+1}, k={k}", desks[a], (k,k), rate, degree, formula)
        clock = list(steps(desks[a], (1,1), range(4), 80, False))
        assert [max(r) for r in clock] == [1]+[3*(a+1)**i for i in range(80)]
    case('Fibonacci', ((0,0,2),(1,2,2)), (1,1), phi, 0, lambda t: sp.fibonacci(t+2))
    case('Quadratic', ((1,1,2),(0,2,2)), (1,1), 1, 2, lambda t: 1+t*(t+1)//2)
    case('Exponential and linear', ((0,0,2,3),(1,1,2,3),(2,2,2,2),(3,3,3,3)),
         (1,1,1,1), 2, 1, lambda t: (t+1)*2**t)
    case('Unequal tickets', ((0,0,0),(1,1,2)), (2,1), sp.Rational(3,2), 0)
    case('Unreachable growth', ((0,0,2),(1,1,2)), (1,1), 1, 0, lambda t: 1, frozenset({2}))
    print('All exact example checks passed, including the two clocked sequences.')
