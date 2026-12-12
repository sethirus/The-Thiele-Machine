"""Exhaustive checks of ch00_free_trilemma.v on small cases: pick two of finite,
never forgets, and settled for good.

Every claim is checked by listing every case, not by sampling: every world of up to 5
states with every reading and every start; every whole that never forgets made of the
point and an outside of 1, 2 or 3 states, and every whole at all with an outside of 1
or 2; every relation on up to 4 states where no state is entered from two; every
lasso-shaped sequence on 2 or 3 states up to length 6.  The worlds that need
room that never runs out (keep, the counter, Cantor's pairing, the line on the
integers) are checked on a long stretch of the run and on a large window of states.
"""
from itertools import product, permutations
from math import factorial

fails = []
counts = {}

def tally(name):
    counts[name] = counts.get(name, 0) + 1

def orbit(f, x0):
    """The run from x0 until it first lands on a state it has been on.
    Returns the list of states before the repeat and the index where the
    loop starts."""
    seen, seq = {}, []
    x = x0
    while x not in seen:
        seen[x] = len(seq)
        seq.append(x)
        x = f[x]
    return seq, seen[x]

def settled_for_good(f, r, x0):
    """Starts at no, and from some step on reads yes at every step.  On a
    finite world that is: no at the start, yes all the way round the loop."""
    seq, loop = orbit(f, x0)
    return (not r[x0]) and all(r[y] for y in seq[loop:])

def never_forgets_along(f, x0):
    seq, loop = orbit(f, x0)
    # the states of the run are seq (the run never leaves them); the run
    # forgets along itself when two different states of it land on one
    images = {}
    for y in seq:
        z = f[y]
        if z in images and images[z] != y:
            return False
        images[z] = y
    return True

# ---- (a), (b), (c) on every world with up to 5 states -------------------
for n in range(1, 6):
    X = range(n)
    for img in product(X, repeat=n):
        f = dict(zip(X, img))
        inj = len(set(img)) == n
        for rbits in product((False, True), repeat=n):
            r = dict(zip(X, rbits))
            # done stays done everywhere?
            keeps = all(r[f[x]] for x in X if r[x])
            for x0 in X:
                s = settled_for_good(f, r, x0)
                nfa = never_forgets_along(f, x0)
                seq, loop = orbit(f, x0)
                if s:
                    tally('settled runs')
                # (c) on a run: finite room + never forgets along -> not settled
                if nfa and s:
                    fails.append(('trilemma on a run', n, img, rbits, x0))
                # (c) whole world
                if inj and s:
                    fails.append(('trilemma', n, img, rbits, x0))
                # (a) contrapositive form on a finite world: a run that never
                # forgets along itself comes back to its start
                if nfa and loop != 0:
                    fails.append(('never forgets along but loops elsewhere', n, img, x0))
            if inj and keeps:
                # global form: the reading never changes
                for x in X:
                    if r[f[x]] != r[x]:
                        fails.append(('reading kept', n, img, rbits, x))
        if inj:
            tally('injective worlds')
            for x in X:
                # (b) comes around within n steps
                y, p = f[x], 1
                while y != x and p <= n:
                    y, p = f[y], p + 1
                if not (y == x and 1 <= p <= n):
                    fails.append(('comes around', n, img, x))
                # k! steps put every state back
                y = x
                for _ in range(factorial(n)):
                    y = f[y]
                if y != x:
                    fails.append(('power is still', n, img, x))
            if set(img) != set(X):
                fails.append(('every state has a past', n, img))

# the bound in (b) is reached: a single loop through all n states
for n in range(1, 8):
    f = {x: (x + 1) % n for x in range(n)}
    y, p = f[0], 1
    while y != 0:
        y, p = f[y], p + 1
    if p != n:
        fails.append(('bound reached', n))

# ---- (d) the point and a finite outside ----------------------------------
O, I, N = 'open', 'shut is', 'shut isnt'
S = [O, I, N]
shut = {O: False, I: True, N: True}

def point_checks(G, W, k, tag):
    # whole-world rule: shut stays shut everywhere
    rule = all(shut[G[w][0]] for w in W if shut[w[0]])
    inj = len(set(G.values())) == len(W)
    for e0 in range(k):
        w0 = (O, e0)
        seq, loop = orbit(G, w0)
        # along-the-run rule: once shut, stays shut along this run
        along = True
        full = seq + seq[loop:]  # one extra lap is enough on a finite run
        for a, b in zip(full, full[1:]):
            if shut[a[0]] and not shut[b[0]]:
                along = False
        ever_shut = any(shut[w[0]] for w in seq)
        nfa = never_forgets_along(G, w0)
        if nfa and along and ever_shut:
            fails.append(('point run never shuts', tag, k, e0))
        if inj and rule and G[w0][0] != O:
            fails.append(('point never shuts', tag, k, e0))
        if (not inj) and rule and G[w0][0] != O:
            tally('forgetting worlds where the point shuts, outside %d' % k)

for k in (1, 2, 3):
    W = [(s, e) for s in S for e in range(k)]
    for perm in permutations(W):
        G = dict(zip(W, perm))
        tally('whole worlds that never forget, outside %d' % k)
        point_checks(G, W, k, 'perm')

# every whole world, forgetting or not, with outside of size 1 or 2: the run
# form only asks never-forgets along the run
for k in (1, 2):
    W = [(s, e) for s in S for e in range(k)]
    for img in product(W, repeat=len(W)):
        G = dict(zip(W, img))
        tally('whole worlds, outside %d' % k)
        point_checks(G, W, k, 'all')

# ---- endless outsides: checked on long stretches -------------------------
def keep(w):
    s, n = w
    if s == O: return (I, 2 * n + 1)
    if s == I: return (I, 2 * n)
    return (s, n)

def front_desk(w):
    s, n = w
    if s == O: return (I, 0) if n == 0 else (O, n)
    if s == I: return (I, n + 1)
    return (s, n)

def cantor(a, b):
    return (a + b) * (a + b + 1) // 2 + b   # Coq's Cantor.to_nat (x, y)

def fold_in(w):
    s, (a, b) = w
    if s == O: return (I, (cantor(a, b), 0))
    if s == I: return (I, (a, b + 1))
    return (s, (a, b))

def check_injective(g, states, tag):
    seen = {}
    for w in states:
        y = g(w)
        if y in seen and seen[y] != w:
            fails.append(('forgets', tag, w, seen[y]))
        seen[y] = w

check_injective(keep, [(s, n) for s in S for n in range(2000)], 'keep')
check_injective(front_desk, [(s, n) for s in S for n in range(2000)], 'front desk')
check_injective(fold_in, [(s, (a, b)) for s in S for a in range(60) for b in range(60)], 'fold in')

# Coq's Cantor.to_nat (x, y) is defined as y + (1 + 2 + ... + (x + y)); the closed
# form used here is checked against that sum.
for a in range(40):
    for b in range(40):
        if cantor(a, b) != b + sum(range(a + b + 1)):
            fails.append(('cantor formula', a, b))

def run_from(g, w0, steps):
    out = [w0]
    for _ in range(steps):
        out.append(g(out[-1]))
    return out

for g, w0, tag in ((keep, (O, 0), 'keep'), (front_desk, (O, 0), 'front desk'),
                   (fold_in, (O, (0, 0)), 'fold in')):
    rr = run_from(g, w0, 300)
    if not all(shut[w[0]] for w in rr[1:]):
        fails.append(('settles', tag))
    outs = [w[1] for w in rr[1:]]
    if len(set(outs)) != len(outs):
        fails.append(('outside keeps moving', tag))
    if len(set(rr)) != len(rr):
        fails.append(('never comes back', tag))

# keep pays one more binary digit every step; the counters pay about log
digits_keep = run_from(keep, (O, 0), 64)[64][1].bit_length()
digits_desk = run_from(front_desk, (O, 0), 64)[64][1].bit_length()
if not (digits_keep == 64 and digits_desk <= 7):
    fails.append(('digit count', digits_keep, digits_desk))

# keep is one way: no state steps to an open state
for s in S:
    for n in range(500):
        if keep((s, n))[0] == O:
            fails.append(('keep one way', s, n))

# ---- both ways: the line on the integers ---------------------------------
def line(w):
    s, z = w
    if s == O:
        if z < 0: return (O, z + 1)
        if z == 0: return (I, 1)
        return (O, z)
    if s == I:
        return (I, z + 1) if z >= 1 else (I, z)
    return (N, z)

def line_back(w):
    s, z = w
    if s == O:
        return (O, z - 1) if z <= 0 else (O, z)
    if s == I:
        if z == 1: return (O, 0)
        if z >= 2: return (I, z - 1)
        return (I, z)
    return (N, z)

for s in S:
    for z in range(-500, 501):
        if line_back(line((s, z))) != (s, z) or line(line_back((s, z))) != (s, z):
            fails.append(('line both ways', s, z))
        if shut[s] and line((s, z))[0] != s:
            fails.append(('line keeps shut shut', s, z))
rr = run_from(line, (O, 0), 300)
if not all(shut[w[0]] for w in rr[1:]):
    fails.append(('line settles',))
back = run_from(line_back, (O, 0), 300)
if not all(w[0] == O for w in back) or len(set(back)) != len(back):
    fails.append(('line has endless open past',))

# both ways and shut stays shut, on every finite whole world: some open
# state stays open, the past of an open state is open
for k in (1, 2, 3):
    W = [(s, e) for s in S for e in range(k)]
    for perm in permutations(W):
        G = dict(zip(W, perm))
        if all(shut[G[w][0]] for w in W if shut[w[0]]):
            inv = {v: u for u, v in G.items()}
            for w in W:
                if not shut[w[0]] and shut[inv[w][0]]:
                    fails.append(('open past', k, w))

# ---- the schedule left out -----------------------------------------------
def schedule(t, b): return (not b) if t == 0 else b
b, srun = False, [False]
for t in range(50):
    b = schedule(t, b)
    srun.append(b)
if not (srun[0] is False and all(srun[1:])):
    fails.append(('schedule settles one run',))
if schedule(0, True) is not False:
    fails.append(('schedule opens what was shut',))

# ---- the machine that stops ----------------------------------------------
stop = {O: I, I: None, N: None}
x, steps = O, [O]
for _ in range(5):
    x = stop[x] if x is not None else None
    steps.append(x)
if steps[1] != I or any(s is not None for s in steps[2:]):
    fails.append(('stops',))
# every total answer for the stopped states that keeps shut shut forgets
for gi in product(S, repeat=2):
    g = {O: I, I: gi[0], N: gi[1]}
    if all(shut[g[s]] for s in (I, N)) and len(set(g.values())) == 3:
        fails.append(('answer what next', gi))

# ---- the outside picks the next state -----------------------------------
# every relation on up to 4 states where no state is entered from two
# different states: no path from a "no" state stays on "yes" forever
def can_stay_yes_forever(R, Y, n):
    good = set(x for x in range(n) if x in Y)
    changed = True
    while changed:          # states of Y with a Y-successor that is still good
        changed = False
        for x in list(good):
            if not any((x, y) in R and y in good for y in range(n)):
                good.discard(x); changed = True
    return good

for n in range(1, 5):
    pairs = [(x, y) for x in range(n) for y in range(n)]
    # in-degree at most one: choose for each y its one predecessor or none
    for preds in product([None] + list(range(n)), repeat=n):
        R = set((preds[y], y) for y in range(n) if preds[y] is not None)
        tally('relations that never forget')
        for rbits in product((False, True), repeat=n):
            Y = set(x for x in range(n) if rbits[x])
            good = can_stay_yes_forever(R, Y, n)
            if not good:
                continue
            for x0 in range(n):
                if x0 in Y:
                    continue
                # can x0 reach a good state?
                seen, stack = {x0}, [x0]
                while stack:
                    x = stack.pop()
                    for y in range(n):
                        if (x, y) in R and y not in seen:
                            seen.add(y); stack.append(y)
                if seen & good:
                    fails.append(('choice trilemma', n, sorted(R), rbits, x0))

# every lasso-shaped sequence on 3 states with a stem and a loop of total
# length at most 6: none never forgets and settles for good
for n in (2, 3):
    for total in range(1, 7):
        for word in product(range(n), repeat=total):
            for a in range(total):          # loop is word[a:]
                def s_(i, word=word, a=a, total=total):
                    return word[i] if i < total else word[a + (i - a) % (total - a)]
                W = 3 * total + 3
                nf = all(s_(i) == s_(j) for i in range(W) for j in range(W)
                         if s_(i + 1) == s_(j + 1))
                for rbits in product((False, True), repeat=n):
                    settled = (not rbits[s_(0)]) and all(rbits[s_(i)] for i in range(a, total))
                    if nf and settled:
                        fails.append(('lasso', word, a, rbits))
                    tally('lasso sequences x readings')

# the wander run: never forgets, comes back before settling, then settles
def wander(n): return [0, 1, 0, 1, 0][n] if n < 5 else n - 5 + 2
def wander_move(x, y):
    return (x == 0 and y == 1) or (x == 1 and y == 0) or (x == 0 and y == 2) or (x >= 2 and y == x + 1)
for z in range(302):
    pre = [x for x in range(302) if wander_move(x, z)]
    if len(pre) > 1:
        fails.append(('wander forgets', z, pre))
if not all(wander_move(wander(i), wander(i + 1)) for i in range(300)):
    fails.append(('wander follows',))
if wander(0) != wander(2) or not all(wander(i) >= 2 for i in range(5, 300)):
    fails.append(('wander shape',))

print('cases:')
for k_, v in sorted(counts.items()):
    print('  %-55s %d' % (k_, v))
print('failures:', len(fails))
for f_ in fails[:10]:
    print(f_)
