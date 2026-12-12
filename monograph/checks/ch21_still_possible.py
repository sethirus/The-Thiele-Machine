"""Chapter twenty-one: counting what is still possible, where nothing is lost.

A part is (X, A): its states X and the ones still possible, A.  Free steps:
reshuffle; bring in something nobody knows about, (X, A) to (X x Z, A x Z);
stop looking at a part, (X x Z, C) to (X, first halves of C).

  1. no set of pairs is bigger than its first halves times the second part;
  2. every chain of free steps on the two counts, through sizes up to 48,
     reaches (m, b) from (n, a) exactly when a/n <= b/m;
  3. the layout that does it, built for every such pair up to size 4;
  4. taking a part from a possible states to fewer, beside k settled bits,
     takes exactly the halvings between the two counts rounded up, and never
     fewer than one.
"""
import itertools
from fractions import Fraction as Fr

fails = []
NMAX = 48

# 1
for nx in range(1, 4):
    for nz in range(1, 4):
        cells = [(x, z) for x in range(nx) for z in range(nz)]
        for mask in range(1, 1 << len(cells)):
            C = [cells[i] for i in range(len(cells)) if mask >> i & 1]
            if len({x for x, _ in C}) * nz < len(C): fails.append(('pairs outside their shadow', nx, nz, mask))

# 2
def free_closure(start):
    seen = {start}; todo = [start]
    while todo:
        N, a = todo.pop()
        nxt = []
        for k in range(2, NMAX // N + 1): nxt.append((N * k, a * k))
        for p in range(1, N + 1):
            if N % p: continue
            q = N // p
            for b in range(max(1, -(-a // q)), min(p, a) + 1): nxt.append((p, b))
        for s in nxt:
            if s not in seen: seen.add(s); todo.append(s)
    return seen
pairs = 0
for n in range(1, 7):
    for a in range(1, n + 1):
        cl = free_closure((n, a))
        for m in range(1, 7):
            for b in range(1, m + 1):
                pairs += 1
                if ((m, b) in cl) != (Fr(a, n) <= Fr(b, m)): fails.append(('free steps against the shares', (n, a), (m, b)))

# 3
built = 0
for n, m in itertools.product(range(1, 5), repeat=2):
    for a in range(1, n + 1):
        for b in range(1, m + 1):
            if a * m > b * n: continue
            pts = a * m
            heights = [1] * b; rest = pts - b
            for i in range(b):
                add = min(n - 1, rest); heights[i] += add; rest -= add
            C = [(y, h) for y in range(b) for h in range(heights[y])]
            built += 1
            if rest != 0 or len(C) != pts or len({y for y, _ in C}) != b or max(h for _, h in C) >= n:
                fails.append(('layout', n, m, a, b))

# 4
raises = 0; least = 99
for n in range(1, 7):
    for a in range(1, n + 1):
        for a2 in range(1, a):
            k = 0
            while True:
                st = (n * 2 ** k, a)
                if st[0] <= NMAX and (n, a2) in free_closure(st): break
                k += 1
                if k > 6: fails.append(('no number of settled bits found', n, a, a2)); break
            want = 0
            while a > 2 ** want * a2: want += 1
            raises += 1; least = min(least, k)
            if k != want: fails.append(('settled bits against the halvings', n, a, a2, k, want))
if least != 1: fails.append(('least settled bits', least))

print('pairs compared: %d; layouts built: %d; raises: %d, least settled bits %d' % (pairs, built, raises, least))
print('failures:', len(fails), fails[:5])
