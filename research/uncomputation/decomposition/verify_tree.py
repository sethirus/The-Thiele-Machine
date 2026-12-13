"""Check the tree statements of ../decomposition.md.

Builds settle_tree.cpp, runs it on complete binary trees of heights 2 to 4
for every room from h + 2 up to where nothing changes, cross-checks heights 2
and 3 against the independent search in settle.py (no symmetry reduction),
and reads the recorded runs in tree_runs/ for heights 5 and 6.  Checks, for
every row (and Lemma 2, copy = move + 1 tick at equal marks, at heights 2, 3):
  T1  zero marks: settle (move) takes exactly twice the zero-mark reach time;
  B2  unlimited time: settle needs exactly the reach marks plus one when reach
      needs any mark (the lower bound is proved for every graph, the match is
      what is checked here);
  B3  settle with e marks is never slower than the book's clean finish with
      e marks plus the commit tick.
Prints the rows.  Takes about five minutes on four cores.
"""
import os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from settle import search, tree

exe = os.path.join(here, 'settle_tree')
if not os.path.exists(exe):
    subprocess.run(['g++', '-O2', '-fopenmp', '-o', exe, os.path.join(here, 'settle_tree.cpp')], check=True)

INF = None
def parse(text):
    rows = []
    for line in text.splitlines():
        m = re.match(r'e=(\d+) reach=(\S+) clean=(\S+) settle_move=(\S+)', line)
        if m:
            f = lambda s: None if s == '-' else int(s)
            rows.append((int(m.group(1)), f(m.group(2)), f(m.group(3)), f(m.group(4))))
    return rows

def first(rows, col):
    for r in rows:
        if r[col] is not None:
            return r[0]
    return None

fails = 0
def check(c, msg):
    global fails
    if not c:
        fails += 1; print('FAIL', msg)

runs = []
for h, rooms, E in [(2, range(4, 8), 4), (3, range(5, 11), 6), (4, range(6, 10), 12)]:
    for S in rooms:
        out = subprocess.run([exe, str(h), str(S), str(E)], capture_output=True, text=True, check=True).stdout
        runs.append((h, S, E, parse(out), True))
for name in sorted(os.listdir(os.path.join(here, 'tree_runs'))):
    m = re.match(r'h(\d+)_S(\d+)\.txt', name)
    text = open(os.path.join(here, 'tree_runs', name)).read()
    rows = parse(text)
    runs.append((int(m.group(1)), int(m.group(2)), rows[-1][0], rows, False))

for h, S, E, rows, fresh in runs:
    if fresh and h <= 3:
        preds, t = tree(h)
        mv = search(preds, t, S, E, 'move')
        check([r[3] for r in rows] == mv, ('cross-check move', h, S))
        rc = search(preds, t, S, E, 'reach')
        check([r[1] for r in rows] == rc, ('cross-check reach', h, S))
        sl = search(preds, t, S, E, 'slot')
        check([r[2] for r in rows] == sl, ('cross-check slot', h, S))
        cp = search(preds, t, S, E, 'copy')
        check(all((a is None and b is None) or (a is not None and b is not None and a == b + 1)
                  for a, b in zip(cp, mv)), ('L2 copy = move + 1', h, S))
    r0, s0 = rows[0][1], rows[0][3]
    check((r0 is None and s0 is None) or s0 == 2 * r0, ('T1', h, S, r0, s0))
    R, W = first(rows, 1), first(rows, 3)
    if R is not None and W is not None:
        check(W == R + (1 if R > 0 else 0), ('B2', h, S, R, W))
    elif R is not None and R + 1 <= E:
        check(False, ('B2 settle not found within budget', h, S))
    for e, rch, cl, st in rows:
        if cl is not None:
            check(st is not None and st <= cl + 1, ('B3', h, S, e, cl, st))
    def front(col):
        out, last = [], None
        for r in rows:
            if r[col] is not None and (last is None or r[col] < last):
                out.append(f'{r[0]}:{r[col]}'); last = r[col]
        return ' '.join(out)
    print(f'h={h} S={S:2d} marks to reach {R}, to settle {W}, to clean {first(rows, 2)} | '
          f'settle {front(3)} | clean {front(2)}')
print(f'{len(runs)} rows; failures: {fails}')
sys.exit(1 if fails else 0)
