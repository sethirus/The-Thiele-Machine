"""Checks of ch00_free_loopholes.v on small cases: every other reading of the words.

Written apart from the proofs: every claim is checked by listing all small worlds (or,
where the world must be endless, a long stretch of it) and looking for a
counterexample.  Two checks draw at random, with a fixed seed: (h1) tests that the coin
never lands two different spreads on one on 2000 random pairs of spreads, and (h3) takes
200 random chance steps, balances each by 4000 rounds of making every row and then
every column add to one, and fails if the open states are left, all together, more
than one chance in a thousand of shutting.  Prints the number of failures per claim.
"""
from itertools import product, permutations, combinations
from fractions import Fraction as F
import random

O, I, N = 'open', 'is', 'isnt'
S3 = [O, I, N]
SHUT = (I, N)
fails = {}
cases = {}

def seen_case(tag):
    cases[tag] = cases.get(tag, 0) + 1

def fail(tag, *info):
    fails.setdefault(tag, []).append(info)

def ok(tag):
    fails.setdefault(tag, [])

def world(k):
    return [(s, e) for s in S3 for e in range(k)]

# ---------------------------------------------------------------- master
# Any finite world, any reading, any step that never forgets and never
# reopens: no open state shuts.  Checked on worlds of 1..5 states with every
# reading and every one-to-one step, and on (point, outside) with outside 1..3.
ok('master')
for n in range(1, 6):
    X = list(range(n))
    for r in product(S3, repeat=n):
        for perm in permutations(X):
            if any(r[x] != O and r[perm[x]] == O for x in X):
                continue
            for x in X:
                if r[x] == O:
                    seen_case('master')
                if r[x] == O and r[perm[x]] != O:
                    fail('master', n, r, perm, x)
for k in (1, 2, 3):
    W = world(k)
    idx = {w: i for i, w in enumerate(W)}
    for perm in permutations(range(len(W))):
        G = {W[i]: W[perm[i]] for i in range(len(W))}
        if any(w[0] != O and G[w][0] == O for w in W):
            continue
        for e in range(k):
            if G[(O, e)][0] != O:
                fail('master', 'product', k, perm)

# ---------------------------------------------------------------- road lemma
# Any step at all (forgetting allowed) on 1..5 states, any reading: a road
# from open that is shut at times 1..N+1 (N = number of shut states) lands
# two of its own states on one.
ok('road')
for n in range(1, 6):
    X = list(range(n))
    for r in product(S3, repeat=n):
        Nsh = sum(1 for x in X if r[x] != O)
        for G in product(X, repeat=n):
            for x0 in X:
                if r[x0] != O:
                    continue
                road = [x0]
                for _ in range(Nsh + 1):
                    road.append(G[road[-1]])
                if all(r[road[i]] != O for i in range(1, Nsh + 2)):
                    seen_case('road')
                    merged = any(road[i + 1] == road[j + 1] and road[i] != road[j]
                                 for i in range(Nsh + 1) for j in range(Nsh + 1))
                    if not merged:
                        fail('road', n, r, G, x0)

# ---------------------------------------------------------------- (a)
ok('a conveyor')
def conveyor(x):
    s, n = x
    if s == O:
        return (O, n - 1) if n > 0 else (I, 0)
    if s == I:
        return (I, n + 1)
    return (N, n)
L = 400
seen = {}
for s in S3:
    for n in range(L):
        y = conveyor((s, n))
        if y in seen:
            fail('a conveyor', 'forgets', (s, n), seen[y])
        seen[y] = (s, n)
        if s != O and y[0] != s:
            fail('a conveyor', 'breaks the rule', (s, n))
for s in S3:                       # every state with room to spare has a past
    for n in range(L - 2):
        if (s, n) not in seen:
            fail('a conveyor', 'no past', (s, n))
for n in range(L // 2):            # every open state shuts at step n+1 and stays
    x = (O, n)
    for t in range(1, n + 50):
        x = conveyor(x)
        if (t >= n + 1) != (x[0] == I):
            fail('a conveyor', 'shut time', n, t)
            break
ok('a keep not onto')
def keep(c, x):
    s, n = x
    if s == O:
        return (c, 2 * n + 1)
    return (s, 2 * n) if s == c else (s, n)
for c in SHUT:
    imgs = {keep(c, (s, n)) for s in S3 for n in range(200)}
    if any(y[0] == O for y in imgs):
        fail('a keep not onto', c)
# endless line on the conveyor: (open, k) is k+1 steps from shutting
ok('a line')
for k in range(60):
    road = [(O, k)]
    for _ in range(k):
        road.append(conveyor(road[-1]))
    if road[-1] != (O, 0) or len(set(road)) != k + 1 or any(x[0] != O for x in road):
        fail('a line', k)

# ---------------------------------------------------------------- (b), (c)
# One step from (point, outside of size k) into (point, outside of size m),
# one-to-one.  Wherever the point shuts, two roads meet in the point and the
# outside keeps them apart (b1 under the law, c2 under never-reopens).
ok('b1'); ok('c2')
for k, m in ((1, 2), (1, 3), (2, 3), (2, 4)):
    D = world(k)
    T = world(m)
    for img in permutations(T, len(D)):
        G = dict(zip(D, img))
        law = all(G[w][0] == w[0] for w in D if w[0] != O)
        reopen = any(w[0] != O and G[w][0] == O for w in D)
        for e in range(k):
            z = G[(O, e)][0]
            if z == O:
                continue
            if law:
                seen_case('b1')
                if not (G[(z, e)][0] == z and G[(O, e)][1] != G[(z, e)][1]):
                    fail('b1', k, m, img, e)
            if not reopen:
                seen_case('c2')
                pts = [G[(s, e)][0] for s in S3]
                pairs = [(s, t) for s, t in combinations(S3, 2) if G[(s, e)][0] == G[(t, e)][0]]
                if not pairs or any(G[(s, e)][1] == G[(t, e)][1] for s, t in pairs):
                    fail('c2', k, m, img, e)
ok('c3')
shift = {O: I, I: N, N: N}
if not (shift[I] == shift[N] and [s for s in S3 if shift[s] == I] == [O]):
    fail('c3')

# ---------------------------------------------------------------- (d)
def subsets(X):
    for bits in product((0, 1), repeat=len(X)):
        yield frozenset(x for x, b in zip(X, bits) if b)

def img(R, A):
    return frozenset(z for x in A for z in R[x])

def sets_never_forget(X, R):
    seen = set()
    for A in subsets(X):
        b = img(R, A)
        if b in seen:
            return False
        seen.add(b)
    return True

def backward_unique(X, R):
    return all(not (R[x] & R[y]) for x, y in combinations(X, 2))

ok('d1'); ok('d4'); ok('d2'); ok('d5 agree')
# point alone, every relation (2^9)
for bits in product((0, 1), repeat=9):
    R = {x: frozenset(z for j, z in enumerate(S3) if bits[3 * i + j]) for i, x in enumerate(S3)}
    shut_stays = all(s in R[s] for s in SHUT)
    if backward_unique(S3, R) and shut_stays and any(z != O for z in R[O]):
        fail('d1', bits)
    no_reopen = all(z != O for s in SHUT for z in R[s])
    if sets_never_forget(S3, R) and no_reopen:
        seen_case('d4')
    if sets_never_forget(S3, R) and no_reopen and any(z != O for z in R[O]):
        fail('d4', bits)
# every relation on 4 states: the set reading forces no shared next and a next for all
for bits in product((0, 1), repeat=16):
    X = list(range(4))
    R = {x: frozenset(z for z in X if bits[4 * x + z]) for x in X}
    if sets_never_forget(X, R):
        seen_case('d5 agree')
    if sets_never_forget(X, R) and not (backward_unique(X, R) and all(R[x] for x in X)):
        fail('d5 agree', bits)
# (point, outside 2): every relation with no shared next (each target picks one source or none)
W = world(2)
for srcs in product([None] + W, repeat=len(W)):
    R = {x: set() for x in W}
    for z, x in zip(W, srcs):
        if x is not None:
            R[x].add(z)
    if not all(R[x] for x in W):
        continue
    if any(x[0] != O and z[0] == O for x in W for z in R[x]):
        continue
    seen_case('d2')
    if any(z[0] != O for x in W if x[0] == O for z in R[x]):
        fail('d2', srcs)
# set reading, (point, outside 2), strict law: shut rows fixed as themselves
ok('d5 strict')
opens = [w for w in W if w[0] == O]
for r1 in subsets(W):
    for r2 in subsets(W):
        R = {w: frozenset([w]) for w in W if w[0] != O}
        R[opens[0]] = r1
        R[opens[1]] = r2
        if sets_never_forget(W, R):
            seen_case('d5 strict')
        if sets_never_forget(W, R) and any(z[0] != O for z in r1 | r2):
            fail('d5 strict', r1, r2)
# (the set reading with shut allowed to switch sides, on (point, outside 2),
# is covered by 'd5 agree' above: in a finite world the set reading already
# forbids a shared next, so 'd2' applies.)
rng = random.Random(1)

# ---------------------------------------------------------------- (e)
perms3 = [dict(zip(S3, p)) for p in permutations(S3)]
ok('e1')
for seq in product(perms3, repeat=4):
    if all(all(g[s] == s for s in SHUT) for g in seq):
        x = O
        for g in seq:
            x = g[x]
            if x != O:
                fail('e1', seq)
ok('e3')
rule_then = lambda t, s: {O: I, I: O, N: N}[s] if t == 0 else s
x = O
for t in range(100):
    x = rule_then(t, x)
    if x != I:
        fail('e3', 'road', t)
if rule_then(0, I) != O:
    fail('e3', 'reopen')
ok('e4')
# finite clock: C of size 1..3, tick any one-to-one map, rules any one-to-one maps
for c in (1, 2, 3):
    C = list(range(c))
    for tick in permutations(C):
        for rules in product(perms3, repeat=c):
            for c0 in C:
                st = (c0, O)
                stayed = True
                for t in range(1, 3 * c * 6 + 2):
                    st = (tick[st[0]], rules[st[0]][st[1]])
                    if st[1] == O:
                        stayed = False
                        break
                if stayed:
                    fail('e4', c, tick, c0)

# ---------------------------------------------------------------- (f)
def partial_injections(X):
    n = len(X)
    for k in range(n + 1):
        for dom in combinations(X, k):
            for img_ in permutations(X, k):
                G = {x: None for x in X}
                G.update(dict(zip(dom, img_)))
                yield G
ok('f1'); ok('f3'); ok('f5'); ok('f5 tight')
for X, label in ((S3, 'alone'), (world(2), 'outside 2')):
    rd = (lambda x: x) if label == 'alone' else (lambda x: x[0])
    Nsh = sum(1 for x in X if rd(x) != O)
    longest = 0
    for G in partial_injections(X):
        if any(rd(x) != O and G[x] is not None and rd(G[x]) == O for x in X):
            continue
        for x0 in X:
            if rd(x0) != O or G[x0] is None or rd(G[x0]) == O:
                continue
            seen_case('f5')
            road = [x0]
            while road[-1] is not None and len(road) <= Nsh + 2:
                road.append(G[road[-1]])
            alive = len([y for y in road if y is not None]) - 1   # steps taken
            if alive > Nsh:
                fail('f5', label, G, x0)
            longest = max(longest, alive)
            if label == 'alone' and G[x0] == G[x0] and all(G[s] in (None, s) for s in SHUT):
                if G[G[x0]] is not None:
                    fail('f3', G)
    if longest != Nsh:
        fail('f5 tight', label, longest, Nsh)
# f1 on the point alone: counting the end, ending is forgetting
for vals in product([None] + S3, repeat=3):
    G = dict(zip(S3, vals))
    tot = {None: None}
    tot.update({x: G[x] for x in S3})
    inj_tot = len(set(tot.values())) == len(tot)
    pinj = len([v for v in vals if v is not None]) == len({v for v in vals if v is not None})
    if inj_tot != (pinj and None not in vals):
        fail('f1', vals)

# ---------------------------------------------------------------- (g)
ok('g')
for c in SHUT:
    step = {O: c, I: I, N: N}
    for n in range(1, 6):
        a, b = O, step[O]
        for _ in range(n):
            a, b = step[a], step[b]
        if a != b:
            fail('g', 'future', c, n)
    for bits in product((False, True), repeat=3):
        came_in = dict(zip(S3, bits))
        if all(came_in[step[s]] == (s == O) for s in S3):
            fail('g', 'reader', c, bits)

# ---------------------------------------------------------------- (h)
ok('h1'); ok('h2'); ok('h3')
def coin(d):
    o, i, n = d
    return (o / 2, o / 2 + i, n)
d = (F(1), F(0), F(0))
for n in range(40):
    if d != (F(1, 2 ** n), 1 - F(1, 2 ** n), F(0)):
        fail('h1', n)
    d = coin(d)
if coin((F(1, 3),) * 3) == (F(1, 3),) * 3:
    fail('h1', 'even')
for _ in range(2000):
    a = tuple(F(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3))
    b = tuple(F(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3))
    if a != b and coin(a) == coin(b):
        fail('h1', 'not one-to-one', a, b)
for p, q in product([F(i, 12) for i in range(13)], repeat=2):
    w = 1 - p - q
    if w < 0:
        continue
    img_ = (p / 3, q / 3 + F(1, 3), w / 3 + F(1, 3))
    if img_ == (F(1, 3),) * 3 and (q != 0 or w != 0):
        fail('h2', p, q)
# h3: try to balance a chance step on (point, outside 2) that never reopens
# and gives an open state a chance to shut; Sinkhorn balancing (divide each
# row by its sum, then each column by its sum, over and over) drives every
# open-to-shut chance to zero.
Wl = world(2)
nW = len(Wl)
worst = 0.0
for trial in range(200):
    M = [[rng.random() for _ in Wl] for _ in Wl]
    for i, x in enumerate(Wl):
        for j, y in enumerate(Wl):
            if x[0] != O and y[0] == O:
                M[i][j] = 0.0
    start = sum(M[i][j] for i, x in enumerate(Wl) for j, y in enumerate(Wl) if x[0] == O and y[0] != O)
    for _ in range(4000):
        for i in range(nW):
            row_total = sum(M[i])
            M[i] = [v / row_total for v in M[i]]
        for j in range(nW):
            col_total = sum(M[i][j] for i in range(nW))
            for i in range(nW):
                M[i][j] /= col_total
    leak = sum(M[i][j] for i, x in enumerate(Wl) for j, y in enumerate(Wl) if x[0] == O and y[0] != O)
    seen_case('h3')
    worst = max(worst, leak / start)
    if start > 0 and leak > 1e-3:
        fail('h3', trial, leak)

# ---------------------------------------------------------------- (i)
ok('i2'); ok('i3'); ok('i4')
pick = lambda e: I if e % 2 == 0 else N
def copy_in(x):
    s_, e = x
    if s_ == O:
        return (pick(e), e)
    return (I, 2 * e + 1) if s_ == I else (N, 2 * e)
seen_ = {}
for s_ in S3:
    for e in range(500):
        y = copy_in((s_, e))
        if y in seen_:
            fail('i2', 'forgets', (s_, e), seen_[y])
        seen_[y] = (s_, e)
        if s_ != O and y[0] != s_:
            fail('i2', 'rule')
        if s_ == O and (y[0] == O or y[1] != e):
            fail('i2', 'untouched')
        if (s_ == O) != (y[0] == pick(y[1])):
            fail('i2', 'agreement')
# one step from (point, k) into (point, m), one-to-one, under the law
for k, m in ((1, 2), (1, 3), (2, 3), (2, 4)):
    D = world(k)
    T = world(m)
    for img_ in permutations(T, len(D)):
        G = dict(zip(D, img_))
        if not all(G[w][0] == w[0] for w in D if w[0] != O):
            continue
        for e in range(k):
            z = G[(O, e)][0]
            if z != O and G[(O, e)][1] == e:
                seen_case('i3')
                if G[(z, e)][1] == e:
                    fail('i3', k, m, img_)
        ways = {G[(O, e)][0] for e in range(k)}
        if len(ways) == 1 and O not in ways:
            z = ways.pop()
            seen_case('i4')
            for e in range(k):
                for e2 in range(k):
                    if G[(O, e)][1] == G[(z, e2)][1]:
                        fail('i4', k, m, img_)

# ---------------------------------------------------------------- (j)
# one-to-one step from a world X into a world Y (sizes 1..4, every reading):
# shut states of Y >= shut states of X + open states of X that shut.
ok('j1')
for nx in range(1, 5):
    for ny in range(nx, 5):
        for rX in product(S3, repeat=nx):
            for rY in product(S3, repeat=ny):
                shutY = sum(1 for y in rY if y != O)
                shutX = sum(1 for x in rX if x != O)
                for img_ in permutations(range(ny), nx):
                    if any(rX[x] != O and rY[img_[x]] == O for x in range(nx)):
                        continue
                    shuttings = sum(1 for x in range(nx) if rX[x] == O and rY[img_[x]] != O)
                    if shuttings:
                        seen_case('j1')
                    if shutY < shutX + shuttings:
                        fail('j1', rX, rY, img_)
# (a9) after shutting the road never comes back, on the conveyor and on keep
ok('a9')
for start in [(O, n) for n in range(20)]:
    road = [start]
    for _ in range(80):
        road.append(conveyor(road[-1]))
    t = next(i for i, x in enumerate(road) if x[0] != O)
    after = road[t - 1:]
    if len(set(after)) != len(after):
        fail('a9', start)
# (h4) certainly-open has a past only when the point never moves
ok('h4')
grid = [F(i, 6) for i in range(7)]
for p_, q_ in product(grid, repeat=2):
    w_ = 1 - p_ - q_
    if w_ < 0:
        continue
    for a_, b_ in product(grid, repeat=2):
        c_ = 1 - a_ - b_
        if c_ < 0:
            continue
        img2 = (a_ * p_, a_ * q_ + b_, a_ * w_ + c_)
        if img2 == (1, 0, 0) and (p_, q_, w_) != (1, 0, 0):
            fail('h4', p_, q_, a_, b_)

total = 0
for tag in sorted(fails):
    print(f'{tag:18s} failures: {len(fails[tag])}')
    for f_ in fails[tag][:3]:
        print('   ', f_)
    total += len(fails[tag])
print('total failures:', total)
print('cases where the premises held:', dict(sorted(cases.items())))
print('h3: worst remaining open-to-shut chance, as a share of the start: %.2e' % worst)
