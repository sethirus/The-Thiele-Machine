import functools, math, json
import numpy as np
import strip, onebit

@functools.lru_cache(None)
def crow_t(S, N):
    """first min(N, 2^(S-1)) entries of c^S"""
    if S == 1: return (1,)
    L = 2 ** (S - 2)
    prev = crow_t(S - 1, min(N, L))
    out = [1]; i = 1; j = 0
    target = min(N, 2 * L)
    while len(out) < target:
        a = prev[i] if i < len(prev) and i < L else None
        bb = out[j] + prev[j] if j < len(prev) and j < len(out) else None
        if bb is None or (a is not None and a <= bb):
            out.append(a); i += 1
        else:
            out.append(bb); j += 1
    return tuple(out)

def price(N, S, M, clean):
    if S < 1: return None
    if S == 1: return 1 if N == 1 else None
    wall = strip.clean_wall(S, M) if clean else strip.reach_wall(S, M)
    if N > wall: return None
    pool = list(crow_t(S, N))
    if not clean:
        for s in range(1, S): pool += list(crow_t(s, N))
    if M:
        ch = list(crow_t(S - 1, N)); ch[0] = 2
        pool += ch * min(M, N)
    pool.sort()
    return sum(pool[:N])

# cross-check truncated version against strip.price_*
for S in range(1, 7):
    for M in range(0, 4):
        for N in range(1, 40):
            assert price(N, S, M, False) == strip.price_reach(N, S, M)
            assert price(N, S, M, True) == strip.price_clean(N, S, M)

def least_room(n, clean):
    S = 1
    while (strip.clean_wall(S, 0) if clean else strip.reach_wall(S, 0)) < n: S += 1
    return S

def marks_and_time(n, S, clean):
    if S < 1: return (None, None)
    if S == 1: return (0, 1) if n == 1 else ('impossible', None)
    M = strip.min_marks(n, S, clean)
    return M, price(n, S, M, clean)

@functools.lru_cache(None)
def word(n):
    if n < 1:
        raise ValueError("empty composition")
    if n == 1:
        return 1
    return 4 + 2 * word(n//2) + 2 * word(n - n//2)

def ops_word_linear(n): return 2 * word(n) + 2
def ops_word_const(n): return 2 * word(n) + 6
def ops_direct_k2(n): return 3 * 2 ** n - 2
def ops_direct_k3(n): return (5 * 3 ** n - 3) // 2
def ops_direct_b2(n): return (7 * 4 ** n - 4) // 3

def fmt(x):
    if x is None: return '-'
    if isinstance(x, str): return x
    if x >= 10 ** 7: return f'{x:.3g}'
    return f'{x:,}'

out = {}
lines = ["Game ticks and register gates use different input rules. A first-square toggle takes one game tick. The one-item translation in chainprog.py uses 4(k−1) gates for it. See README.md for the common-input test. A dash omits very large direct counts or an infeasible clock."]
def table(title, header, rows):
    lines.append(f'\n### {title}\n')
    lines.append('| ' + ' | '.join(header) + ' |')
    lines.append('|' + '---|' * len(header))
    for r in rows: lines.append('| ' + ' | '.join(fmt(x) for x in r) + ' |')

J = list(range(1, 9)) + [10, 12, 16, 20]
# ---------- reversible pebbling least room ----------
for (k, b) in [(2, 1), (3, 2), (4, 2)]:
    rows = []
    for j in J:
        n = 2 ** j
        Sr, Sc = least_room(n, False), least_room(n, True)
        rows.append((n, Sr, Sr * b, price(n, Sr, 0, False), Sc, Sc * b, price(n, Sc, 0, True)))
    table(f'Reversible pebbling at least room, b={b} (k={k})', ['n', 'S reach', 'bits', 'least ticks (reach)', 'S clean', 'bits', 'least ticks (clean)'], rows)

# ---------- k=2 equal-bits comparison ----------
rows = []
for j in J:
    n = 2 ** j
    a1 = onebit.count_ops(2, n, 'aff')
    m3r, t3r = marks_and_time(n, 3, False); m3c, t3c = marks_and_time(n, 3, True)
    w6 = ops_word_const(n)
    m6r, t6r = marks_and_time(n, 6, False); m6c, t6c = marks_and_time(n, 6, True)
    rows.append((n, a1, m3r, t3r, m3c, t3c, w6, m6r, t6r, m6c, t6c))
table('k=2 (b=1): algebra vs pebbling at the SAME register bits (algebra: 0 erasures)',
      ['n', '1-bit BOC ops @3 bits', 'peb@3 reach marks', 'ticks', 'peb@3 clean marks', 'ticks',
       'word BOC ops @6 bits', 'peb@6 reach marks', 'ticks', 'peb@6 clean marks', 'ticks'], rows)
rows = []
for n in [1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 32]:
    rows.append((n, ops_direct_k2(n), n - 3 if n > 3 else 0, price(n, 2, max(0, n - 3), False),
                 max(0, n - 2), price(n, 2, max(0, n - 2), True)))
table('k=2 direct algebra (2 bits, exponential) vs pebbling at 2 slots', ['n', 'direct ops @2 bits', 'peb@2 reach marks', 'ticks', 'peb@2 clean marks', 'ticks'], rows)

# ---------- k=3, k=4 ----------
for k in (3, 4):
    b = 2
    rows = []
    for j in J:
        n = 2 ** j
        o1 = onebit.count_ops(k, n, 'mat')
        wb = 3 * k * k + b
        Sw = wb // b
        mw, tw = marks_and_time(n, Sw, False); mwc, twc = marks_and_time(n, Sw, True)
        if k == 3:
            dir_bits, dir_ops = 4, (ops_direct_k3(n) if n <= 40 else None)
        else:
            dir_bits, dir_ops = 6, (ops_direct_b2(n) if n <= 40 else None)
        Sd = dir_bits // b
        md, td = marks_and_time(n, Sd, False); mdc, tdc = marks_and_time(n, Sd, True)
        rows.append((n, o1, 'impossible' if n > 1 else 0, dir_ops, ops_direct_k2(n) if n <= 40 else None, md, td, mdc, tdc, ops_word_linear(n), mw, tw, mwc, twc))
    table(f'k={k} (b=2): algebra vs pebbling at the same bits',
          ['n', '1-bit BOC ops @3 bits', 'peb@3 bits (1 slot)', f'{k}-call direct ops @{dir_bits} bits', f'two reads @{dir_bits} bits', f'peb@{dir_bits} reach marks', 'ticks',
           'clean marks', 'ticks', f'word BOC ops @{3*k*k+b} bits', f'peb@{3*k*k+b} reach marks', 'ticks', 'clean marks', 'ticks'], rows)

# ---------- growth exponents ----------
rows = []
for k in (2, 3, 4, 5, 8):
    c1 = onebit.count_ops(k, 2 ** 10, 'mat'); c2 = onebit.count_ops(k, 2 ** 11, 'mat')
    rows.append((k, math.log2(c2 / c1), 2 + math.log2(k)))
table('1-bit matrix-entry BOC: measured exponent log2(ops(2n)/ops(n)) at n=1024 vs 2+log2 k', ['k', 'measured', '2+log2 k'], rows)
rows = []
for k in range(2, 17):
    b = max(1, math.ceil(math.log2(k)))
    rows.append((k, b, onebit.regs_for(b), onebit.count_ops(k, 2 ** 8, 'mat'), 3 * k * k + b, ops_word_linear(2 ** 8)))
table('Width vs k at n=256: 1-bit BOC bits/ops vs word BOC bits/ops', ['k', 'b', '1-bit BOC bits', 'ops n=256', 'word BOC bits', 'ops n=256'], rows)

# ---------- crossover: word BOC vs least reversible room ----------
rows = []
for k in range(2, 17):
    b = max(1, math.ceil(math.log2(k)))
    wb = 3 * k * k + b
    wbk2 = 6 if k == 2 else None
    # least n with b*S_min(n) > wb  (reach: S_min = ceil(log2(n+1)); clean: 1+ceil(log2 n))
    Sneed = wb // b + 1
    n_reach = 2 ** (Sneed - 1)       # least n with ceil(log2(n+1)) >= Sneed
    n_clean = 2 ** (Sneed - 2) + 1   # least n with 1+ceil(log2 n) >= Sneed
    rows.append((k, b, wb, f'2^{Sneed-1}', f'2^{Sneed-2}+1'))
table('Crossover for word (function-valued) BOC: least n where it uses FEWER bits than reversible pebbling', ['k', 'b', 'B_word=3k^2+b', 'n (vs reach room)', 'n (vs clean room)'], rows)

open('tables.md', 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
