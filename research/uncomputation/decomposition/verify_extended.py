"""Extended strip checks for ../decomposition.md, sections 4b and 7 (items E and D3).

Builds strip_search.cpp and checks, against exact search:

  D3  input in the room: the least marks of the settle-and-forget job, the
      input's own wipe included, are 1 + ceil((n - 2^(S-1) + 1)^+ / 2^(S-2)),
      for S = 2..6 and every n up to 63 (n + 1 bit positions fit in 64);
  C1  input glued: the least marks are 0 for n <= 2^S - 1 and
      1 + ceil((n - 2^S + 1) / 2^(S-2)) beyond, same ranges (n <= 64);
  E   time: for every budget M, the least ticks of the move-form settle are
        min( 2 R0(n, S),
             Cl(n, S, M) + 1,
             min over 1 <= a < n of Cl(a, S, M - 1) + 2 R0(n - a, S - 1) + 1 ),
      where R0 is the book's zero-mark reach price and Cl its clean price
      (price lists in ../algebraic/chains/strip.py); ranges in TIME below.
Prints a summary and writes extended_tables.txt.  About five minutes on four cores.
"""
import os, subprocess, sys, functools
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'algebraic', 'chains'))
from strip import price_reach, price_clean

exe = os.path.join(here, 'strip_search')
if not os.path.exists(exe):
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(here, 'strip_search.cpp')], check=True)

INF = float('inf')
def nz(x): return INF if x is None else x
def cdiv(a, b): return -(-a // b)

def room_formula(n, S):
    return 1 + max(0, cdiv(n - 2 ** (S - 1) + 1, 2 ** (S - 2)))

def glued_formula(n, S):
    return 0 if n <= 2 ** S - 1 else 1 + cdiv(n - 2 ** S + 1, 2 ** (S - 2))

def settle_time_formula(n, S, M):
    best = 2 * nz(price_reach(n, S, 0))
    best = min(best, nz(price_clean(n, S, M)) + 1)
    if S >= 2 and M >= 1:
        for a in range(1, n):
            best = min(best, nz(price_clean(a, S, M - 1)) + 2 * nz(price_reach(n - a, S - 1, 0)) + 1)
    return best

def run(args):
    out = subprocess.run([exe] + [str(a) for a in args], capture_output=True, text=True, check=True).stdout
    return args, [int(x) for x in out.split()]

MARKS = [(S, n, kind) for S in range(2, 7) for kind in ('room', 'glued')
         for n in range(1, (63 if kind == 'room' else 64) + 1)]
TIME = {2: (16, 16), 3: (24, 10), 4: (32, 8), 5: (40, 7), 6: (44, 6), 7: (30, 4)}   # S: (largest n, largest M)
TJOBS = [('time', S, n, TIME[S][1]) for S in TIME for n in range(1, TIME[S][0] + 1)]

if __name__ == '__main__':
    fails = 0
    lines = []
    with Pool(4) as pool:
        res = pool.map(run, [('marks', S, n, k) for S, n, k in MARKS] + TJOBS, chunksize=1)
    for args, vals in res:
        if args[0] == 'marks':
            _, S, n, kind = args
            f = room_formula(n, S) if kind == 'room' else glued_formula(n, S)
            if vals[0] != f:
                fails += 1; print('FAIL', kind, S, n, vals[0], f)
            lines.append(f'marks {kind:5s} S={S} n={n:2d}: search {vals[0]}, formula {f}')
        else:
            _, S, n, Mm = args
            for M, t in enumerate(vals):
                f = settle_time_formula(n, S, M)
                e = INF if t < 0 else t
                if e != f:
                    fails += 1; print('FAIL time', S, n, M, e, f)
            lines.append(f'time S={S} n={n:2d}: ticks for M = 0..{Mm}: ' + ' '.join('-' if t < 0 else str(t) for t in vals))
    open(os.path.join(here, 'extended_tables.txt'), 'w').write('\n'.join(lines) + '\n')
    nm = len(MARKS); nt = sum(TIME[S][1] + 1 for S in TIME for n in range(1, TIME[S][0] + 1))
    print(f'{nm} unlimited-time cases (input in the room and glued), {nt} timed (n, S, M) cases; failures: {fails}')
    sys.exit(1 if fails else 0)
