"""Check the chain statements of ../decomposition.md against exact search.

For every room S and length n in the ranges below, settle.py searches four
games on the strip (reach, slot = the book's clean finish, copy, move) for
every mark budget up to MMAX, and this script checks:

  L2  copy and move need the same marks for every budget, and copy takes
      exactly one tick more;
  T1  zero marks: move takes 2 R(n,S) ticks and copy 2 R(n,S) + 1, where R is
      the book's least reach time (price list, ../algebraic/chains/strip.py);
  T2  unlimited time: the least marks to settle are 0 if n <= 2^S - 1 and
      1 + ceil((n - 2^S + 1) / 2^(S-2)) otherwise (S >= 2), i.e. the reach
      marks plus one return mark;
  T3  floor time (move 2n ticks, copy 2n+1, slot 2n-1): the least marks are
      ceil((n - S)/(S - 1)) for n > S and 0 otherwise, the same for settle
      and slot;
  T4  move(M) <= slot(M) + 1 for every budget M (settling after the book's
      clean finish), so W(T) <= F_slot(T - 1) for every time T;
  E   for every budget M, move(M) = min(2 R0(n, S), Cl(n, S, M) + 1,
      min over 1 <= a < n of Cl(a, S, M - 1) + 2 R0(n - a, S - 1) + 1),
      with R0 and Cl the book's zero-mark reach and clean price lists
      (the law at every time, proved in section 4; see verify_extended.py for more
      cases and verify_E_proof.py for the lemmas of its proof);
  and it prints the defect F_slot(T-1) - W(T) over all T.
Also the input-in-room variant (section 6): its least marks against
1 + W(n, S-1).
Writes chain_tables.txt.  Runs in about a minute.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'algebraic', 'chains'))
from settle import chain_table, least_marks, frontier
from strip import price_reach, price_clean

RANGES = {2: 10, 3: 17, 4: 27, 5: 22}
MMAX = 8
fails = 0
lines = []


def check(cond, msg):
    global fails
    if not cond:
        fails += 1
        print('FAIL', msg)


def ceil_div(a, b):
    return -(-a // b)


def settle_marks_formula(n, S):
    if S == 1:
        return 0 if n == 1 else None
    if n <= 2 ** S - 1:
        return 0
    return 1 + ceil_div(n - 2 ** S + 1, 2 ** (S - 2))


def floor_marks_formula(n, S):
    if n <= S:
        return 0
    if S == 1:
        return None
    return ceil_div(n - S, S - 1)


INF = float('inf')


def settle_time_formula(n, S, M):
    nz = lambda x: INF if x is None else x
    best = 2 * nz(price_reach(n, S, 0))
    best = min(best, nz(price_clean(n, S, M)) + 1)
    if S >= 2 and M >= 1:
        for a in range(1, n):
            best = min(best, nz(price_clean(a, S, M - 1)) + 2 * nz(price_reach(n - a, S - 1, 0)) + 1)
    return best


def marks_within(tab, T):
    """least marks with at most T ticks, from a table ticks[M]"""
    for m, x in enumerate(tab):
        if x is not None and x <= T:
            return m
    return None


cases = 0
for S, nmax in RANGES.items():
    for n in range(1, nmax + 1):
        mm = MMAX if S > 2 else nmax
        R = chain_table(n, S, mm, 'reach')
        L = chain_table(n, S, mm, 'slot')
        C = chain_table(n, S, mm, 'copy')
        V = chain_table(n, S, mm, 'move')
        cases += 1
        # consistency with the book's price lists
        for M in range(mm + 1):
            check(R[M] == price_reach(n, S, M), ('reach price list', n, S, M))
            check(L[M] == price_clean(n, S, M), ('clean price list', n, S, M))
        # L2
        for M in range(mm + 1):
            check((C[M] is None) == (V[M] is None), ('copy/move feasibility', n, S, M))
            if C[M] is not None:
                check(C[M] == V[M] + 1, ('copy = move + 1', n, S, M, C[M], V[M]))
        # T1
        r0 = price_reach(n, S, 0)
        if r0 is not None:
            check(V[0] == 2 * r0 and C[0] == 2 * r0 + 1, ('zero-mark clock', n, S, V[0], r0))
        else:
            check(V[0] is None, ('zero-mark infeasible', n, S))
        # T2 (only where the budget is large enough to see the answer)
        f = settle_marks_formula(n, S)
        if f is not None and f <= mm:
            check(least_marks(V) == f, ('settle marks', n, S, least_marks(V), f))
            rm = least_marks(R)
            check(least_marks(V) == rm + (1 if rm > 0 else 0), ('W = R + [R>0]', n, S))
        elif f is None:
            check(least_marks(V) is None, ('settle impossible', n, S))
        # T3
        g = floor_marks_formula(n, S)
        if g is not None and g <= mm:
            check(marks_within(V, 2 * n) == g, ('floor move', n, S, marks_within(V, 2 * n), g))
            check(marks_within(C, 2 * n + 1) == g, ('floor copy', n, S))
            check(marks_within(L, 2 * n - 1) == g, ('floor slot', n, S, marks_within(L, 2 * n - 1), g))
        # T4
        for M in range(mm + 1):
            if L[M] is not None:
                check(V[M] is not None and V[M] <= L[M] + 1, ('move <= slot + 1', n, S, M))
        # E
        for M in range(mm + 1):
            check((V[M] if V[M] is not None else INF) == settle_time_formula(n, S, M), ('E', n, S, M))
        # defect over time
        Tmax = max(x for x in V if x is not None) + 2 if any(x is not None for x in V) else 0
        defects = []
        for T in range(2 * n, Tmax + 1):
            w = marks_within(V, T)
            fs = marks_within(L, T - 1)
            if w is None:
                continue
            if fs is None:
                defects.append((T, 'inf'))
            elif fs - w:
                defects.append((T, fs - w))
        lines.append(f'S={S} n={n:2d} reach {frontier(R)} | slot {frontier(L)} | move {frontier(V)} | '
                     f'settle marks {least_marks(V)} | (T, F_slot(T-1)-W(T)) where positive: {defects}')

# input in room (section 6)
lines.append('')
lines.append('input in room: least marks (input wipe included), against 1 + W(n, S-1)')
for S in (2, 3, 4):
    for n in range(1, 12):
        a = chain_table(n, S, 12, 'move', True)
        b = chain_table(n, S - 1, 12, 'move')
        la, lb = least_marks(a), least_marks(b)
        pred = None if lb is None else 1 + lb
        fm = 1 + (0 if n <= 2 ** (S - 1) - 1 else ceil_div(n - 2 ** (S - 1) + 1, 2 ** (S - 2)))
        check(la == fm, ('input-in-room formula', S, n, la, fm))
        lines.append(f'S={S} n={n:2d} in-room marks {la}  1+W(n,S-1) {pred}  frontier {frontier(a)}')

open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'chain_tables.txt'), 'w').write('\n'.join(lines) + '\n')
print(f'{cases} (n, S) cases, budgets up to {MMAX}; failures: {fails}')
sys.exit(1 if fails else 0)
