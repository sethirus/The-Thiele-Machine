"""Exhaustive checks of ch00_free_room.v on small cases: how much room the shutting takes.

The point: O (open), I (shut as the point), N (shut as not the point).  A whole is a map
on (point, outside) pairs, and "never forgets" means one to one.  Every claim is checked
by listing every case on small outsides (up to 3 outside states, every move on 3 and 4
part states).  The rules that need room that never runs out (keep, the counter,
split_shift) are checked on the first few hundred outside numbers, and the rules on a
finite room (the cycle, twice) on every room of up to 59 and 78 numbers.
"""
from itertools import product, permutations, combinations

O, I, N = 'O', 'I', 'N'
S = [O, I, N]
fails = []


def close(s, c):
    return s if s != O else (I if c == 'is' else N)


def shut(c):
    return close(O, c)


def one_to_one_on(G, dom):
    seen = {}
    for x in dom:
        y = G[x]
        if y in seen and seen[y] != x:
            return False
        seen[y] = x
    return True


# 1. Shutting both roads over E0 lands on exactly 2|E0| outside states; impossible in fewer.
for n in (1, 2, 3):
    E = list(range(n))
    W = [(s, e) for s in S for e in E]
    for m in range(1, n + 1):
        for E0 in combinations(E, m):
            for c in ('is', 'isnt'):
                dom = [(s, e) for s in (O, shut(c)) for e in E0]
                found = False
                # every assignment of the 2m road states to whole states with the point shut c
                for outs in product(E, repeat=len(dom)):
                    G = {x: (shut(c), o) for x, o in zip(dom, outs)}
                    if not one_to_one_on(G, dom):
                        continue
                    found = True
                    if len(set(outs)) != 2 * m:
                        fails.append(('1 count', n, E0, c, outs))
                if found != (2 * m <= n):
                    fails.append(('1 exists', n, E0, c, found))

# 1b. Same, over every map G on the whole world with |E| <= 2 (no shortcut in how G is built).
for n in (1, 2):
    E = list(range(n))
    W = [(s, e) for s in S for e in E]
    for img in product(W, repeat=len(W)):
        G = dict(zip(W, img))
        for c in ('is', 'isnt'):
            for m in range(1, n + 1):
                for E0 in combinations(E, m):
                    dom = [(s, e) for s in (O, shut(c)) for e in E0]
                    if all(G[x][0] == shut(c) for x in dom) and one_to_one_on(G, dom):
                        if len({G[x][1] for x in dom}) != 2 * m:
                            fails.append(('1b', n, c, E0))

# 2. The growth law for any states in play D inside roads x B covering B.
for b in (1, 2, 3):
    B = list(range(b))
    for c in ('is', 'isnt'):
        R = [(s, e) for s in (O, shut(c)) for e in B]
        for k in range(1, len(R) + 1):
            for D in combinations(R, k):
                if {e for _, e in D} != set(B):
                    continue
                if not (b <= len(D) <= 2 * b):
                    fails.append(('2 bounds', b, D))
                if (len(D) == 2 * b) != (set(D) == set(R)):
                    fails.append(('2 top', b, D))
                outs = [e for _, e in D]
                if (len(D) == b) != (len(set(outs)) == len(outs)):
                    fails.append(('2 bottom', b, D))

# 3. keep: never forgets, moves like going in, fills exactly the first 2M numbers.
def keep(c, s, n):
    if s == O:
        return (shut(c), 2 * n + 1)
    if s == shut(c):
        return (s, 2 * n)
    return (s, n)


for c in ('is', 'isnt'):
    seen = {}
    for s in S:
        for n in range(600):
            y = keep(c, s, n)
            if y[0] != close(s, c):
                fails.append(('3 move', c, s, n))
            if y in seen:
                fails.append(('3 forgets', c, s, n))
            seen[y] = (s, n)
    for M in range(0, 300):
        land = {keep(c, s, e)[1] for s in (O, shut(c)) for e in range(M)}
        if land != set(range(2 * M)):
            fails.append(('3 fill', c, M))
        if M > 0 and max(land) != 2 * M - 1:
            fails.append(('3 digit', c, M))

# 3b. The correlated example: open with 0, shut with 1, outside 0,1 before and 1,2 after.
for c in ('is', 'isnt'):
    D = [(O, 0), (shut(c), 1)]
    if [keep(c, *x)[1] for x in D] != [1, 2]:
        fails.append(('3b', c))

# 4. One more digit: 2M distinct numbers reach 2M - 1 (all assignments below 2M + 2).
for M in (1, 2, 3):
    for outs in permutations(range(2 * M + 2), 2 * M):
        if max(outs) < 2 * M - 1:
            fails.append(('4', M, outs))


# 5. The room factor of a move is its biggest pile: brute force for every move on 3 and 4 states.
def biggest_pile(f, P):
    return max(sum(1 for p in P if f[p] == q) for q in P)


def fits_exists(f, P, r, Ms):
    """Is there a one-to-one whole carrying f with outside n < M landing below r*M, for M in Ms?
    Brute force over the outside values of P x range(max(Ms))."""
    Mmax = max(Ms)
    dom = [(p, n) for p in P for n in range(Mmax)]
    # outside n must land below r*(n+1) (the tightest M with n < M is n + 1)
    choices = [range(r * (n + 1)) for (p, n) in dom]
    for outs in product(*choices):
        seen = set()
        ok = True
        for (p, n), o in zip(dom, outs):
            key = (f[p], o)
            if key in seen:
                ok = False
                break
            seen.add(key)
        if ok:
            return True
    return False


def rank(f, P, p):
    return sum(1 for x in P[:P.index(p)] if f[x] == f[p])


for size in (3, 4):
    P = list(range(size))
    for img in product(P, repeat=size):
        f = dict(zip(P, img))
        Bp = biggest_pile(f, P)
        for r in range(1, size + 1):
            ex1 = fits_exists(f, P, r, [1])
            if ex1 != (Bp <= r):
                fails.append(('5 M=1', img, r, ex1))
            if size == 3 and r <= 2:
                ex2 = fits_exists(f, P, r, [1, 2])
                if ex2 != (Bp <= r):
                    fails.append(('5 M=2', img, r, ex2))
        # the labelled rule with r = biggest pile: one to one and fits for M up to 40
        r = Bp
        seen = {}
        for p in P:
            for n in range(120):
                y = (f[p], r * n + rank(f, P, p))
                if y in seen:
                    fails.append(('5 labelled forgets', img))
                seen[y] = (p, n)
        for M in range(1, 40):
            for p in P:
                for n in range(M):
                    if r * n + rank(f, P, p) >= r * M:
                        fails.append(('5 labelled fits', img, M))

# 6. The eight-state machine: each move's price is the least d with biggest pile <= 2^d.
slots = ['L0', 'L1', 'L2', 'L3']
nxt = {'L0': 'L1', 'L1': 'L2', 'L2': 'L3', 'L3': 'L0'}
FS = [(p, b) for b in (False, True) for p in slots]
moves = [('certify', 1, lambda x: (nxt[x[0]], True))]
moves += [('jump ' + a, 2, (lambda a: lambda x: (a, x[1]))(a)) for a in slots]
moves += [('next', 0, lambda x: (nxt[x[0]], x[1]))]
for name, cost, step in moves:
    f = {x: step(x) for x in FS}
    Bp = biggest_pile(f, FS)
    least = min(d for d in range(10) if Bp <= 2 ** d)
    if least != cost:
        fails.append(('6', name, Bp, least, cost))

# 7. The AND gate: biggest pile 3, so factor 3 is exact and two binary digits are the least.
BB = [(a, b) for a in (False, True) for b in (False, True)]
fand = {x: (x[0] and x[1], False) for x in BB}
if biggest_pile(fand, BB) != 3:
    fails.append(('7 pile',))
if not fits_exists(fand, BB, 3, [1]) or fits_exists(fand, BB, 2, [1]):
    fails.append(('7 factor',))
if min(d for d in range(10) if 3 <= 2 ** d) != 2:
    fails.append(('7 digits',))

# 8. Alone: a never-forgetting step that shuts a known open point doesn't keep that shut.
for img in product(S, repeat=3):
    step = dict(zip(S, img))
    if len(set(img)) == 3:
        for c in ('is', 'isnt'):
            if step[O] == shut(c) and step[shut(c)] == shut(c):
                fails.append(('8', img))
swap = {O: I, I: O, N: N}
if not (len(set(swap.values())) == 3 and swap[O] == I and swap[I] == O):
    fails.append(('8 swap',))

# 9. A finite world that never forgets and keeps shut shut never shuts, from any start;
#    a known-start shut kept by one rule lasts at most |E| ticks, and |E| is reached.
for n in (1, 2, 3):
    E = list(range(n))
    W = [(s, e) for s in S for e in E]
    best = {('is'): 0, ('isnt'): 0}
    for perm in permutations(W):
        G = dict(zip(W, perm))
        for c in ('is', 'isnt'):
            sc = shut(c)
            if all(G[(sc, e)][0] == sc for e in E):
                for e0 in E:
                    if G[(O, e0)][0] == sc:
                        fails.append(('9 finite shuts', n, c, e0))
            for e0 in E:
                x = (O, e0)
                T = 0
                for t in range(1, len(W) + 2):
                    x = G[x]
                    if x[0] != sc:
                        break
                    T = t
                if T > n:
                    fails.append(('9 ticks', n, c, e0, T))
                best[c] = max(best[c], T)
    if best['is'] != n or best['isnt'] != n:
        fails.append(('9 reach', n, best))

# 9b. Only one to one along the run: every map with |E| <= 2, run kept shut T ticks and one to one on
#     the states it passes through, takes distinct outside states at ticks 1..T.
for n in (1, 2):
    E = list(range(n))
    W = [(s, e) for s in S for e in E]
    for img in product(W, repeat=len(W)):
        G = dict(zip(W, img))
        for c in ('is', 'isnt'):
            sc = shut(c)
            for e0 in E:
                xs = [(O, e0)]
                back = {}
                for T in range(1, 9):
                    # extend: one to one on x_0 .. x_{T-1}
                    x = xs[-1]
                    y = G[x]
                    if y in back and back[y] != x:
                        break
                    back[y] = x
                    xs.append(y)
                    if y[0] != sc:
                        break
                    outs = [xs[t][1] for t in range(1, T + 1)]
                    if len(set(outs)) != T:
                        fails.append(('9b', n, img, c, e0, T))

# 10. No finite outside has a one-to-one move that misses something.
for n in range(1, 7):
    for img in product(range(n), repeat=n):
        if len(set(img)) == n and set(img) != set(range(n)):
            fails.append(('10b', n, img))


# The counter: never forgets, keeps shut shut, the shutting step leaves the outside alone,
# after t ticks the outside reads t - 1, and both roads from 0 land on 0 and 1.
def counter(c, s, n):
    if s == O:
        return (shut(c), 0) if n == 0 else (O, n - 1)
    if s == shut(c):
        return (s, n + 1)
    return (s, n)


for c in ('is', 'isnt'):
    seen = {}
    for s in S:
        for n in range(500):
            y = counter(c, s, n)
            if y in seen:
                fails.append(('10 counter forgets', c, s, n))
            seen[y] = (s, n)
            if s != O and y[0] != s:
                fails.append(('10 counter reopens', c, s, n))
    if counter(c, O, 0) != (shut(c), 0) or counter(c, shut(c), 0) != (shut(c), 1):
        fails.append(('10 counter roads', c))
    x = (O, 0)
    for t in range(1, 300):
        x = counter(c, *x)
        if x != (shut(c), t - 1):
            fails.append(('10 counter run', c, t))

# 11. Going in for every outside state, never forgetting, is impossible on a finite outside.
for n in (1, 2):
    E = list(range(n))
    W = [(s, e) for s in S for e in E]
    for c in ('is', 'isnt'):
        for outs in product(E, repeat=len(W)):
            G = {w: (close(w[0], c), o) for w, o in zip(W, outs)}
            if len(set(G.values())) == len(W):
                fails.append(('11', n, c))


# 12. The cycle keeps a known start shut exactly N ticks on a world of N outside numbers.
def cycle(Nn, c, s, n):
    if s == O:
        return (shut(c), 0) if n == 0 else (O, n)
    if s == shut(c):
        return (s, n + 1) if n + 1 < Nn else (O, 0)
    return (s, n)


for Nn in range(1, 60):
    for c in ('is', 'isnt'):
        world = [(s, n) for s in S for n in range(Nn)]
        imgs = [cycle(Nn, c, *x) for x in world]
        if len(set(imgs)) != len(world) or any(y[1] >= Nn for y in imgs):
            fails.append(('12 world', Nn, c))
        x = (O, 0)
        for t in range(1, Nn + 1):
            x = cycle(Nn, c, *x)
            if x != (shut(c), t - 1):
                fails.append(('12 run', Nn, c, t))
        if cycle(Nn, c, *x) != (O, 0):
            fails.append(('12 back', Nn, c))


# 13. twice: a finite world of 2M outside numbers is enough for both roads below M, if it reopens.
def twice(M, c, s, n):
    if s == O:
        return (shut(c), 2 * n + 1) if n < M else (O, n)
    if s == shut(c):
        return (s, 2 * n) if n < M else (O, n - M)
    return (s, n)


for M in range(0, 40):
    for c in ('is', 'isnt'):
        world = [(s, n) for s in S for n in range(2 * M)]
        imgs = [twice(M, c, *x) for x in world]
        if len(set(imgs)) != len(world) or any(y[1] >= 2 * M for y in imgs):
            fails.append(('13 world', M, c))
        for n in range(M):
            if twice(M, c, O, n)[0] != shut(c) or twice(M, c, shut(c), n)[0] != shut(c):
                fails.append(('13 move', M, c, n))
        if M > 0 and twice(M, c, shut(c), M)[0] != O:
            fails.append(('13 reopen', M, c))

# 14. Moves picked from outside: swap once, then do nothing; shut for good, nothing merges.
x = swap[O]
for t in range(100):
    if x != I:
        fails.append(('14', t))


# 15. Part three.  Every state with a past: a whole that lands on every state carries only onto moves
#     (every map f on 3 part states, every permutation of P x E with |E| <= 2).
P3 = [0, 1, 2]
for n in (1, 2):
    E = list(range(n))
    W = [(p, e) for p in P3 for e in E]
    perms = list(permutations(W))
    for img in product(P3, repeat=3):
        f = dict(zip(P3, img))
        onto = set(img) == set(P3)
        carried = any(all(perm[i][0] == f[W[i][0]] for i in range(len(W))) for perm in perms)
        if carried and not onto:
            fails.append(('15', n, img))
        if onto and not carried:
            fails.append(('15 converse sanity', n, img))


# 16. The counter lands on every state; split_shift never forgets, lands on every state, keeps shut shut,
#     and fills exactly the first 2M numbers from both roads below M.
def split_shift(M, c, s, n):
    if s == O:
        return (shut(c), 2 * n + 1) if n < M else (O, n - M)
    if s == shut(c):
        return (s, 2 * n) if n < M else (s, n + M)
    return (s, n)


for c in ('is', 'isnt'):
    hit = {counter(c, s, n) for s in S for n in range(400)}
    for s_ in S:
        for n in range(300):
            if (s_, n) not in hit:
                fails.append(('16 counter past', c, s_, n))
    for M in range(0, 25):
        seen = {}
        for s_ in S:
            for n in range(400):
                y = split_shift(M, c, s_, n)
                if y in seen:
                    fails.append(('16 split forgets', M, c))
                seen[y] = (s_, n)
                if s_ != O and y[0] != s_:
                    fails.append(('16 split reopens', M, c))
        for s_ in S:
            for n in range(300):
                if (s_, n) not in seen:
                    fails.append(('16 split past', M, c, s_, n))
        land = {split_shift(M, c, s_, e)[1] for s_ in (O, shut(c)) for e in range(M)}
        if land != set(range(2 * M)) or any(split_shift(M, c, s_, e)[0] != shut(c)
                                             for s_ in (O, shut(c)) for e in range(M)):
            fails.append(('16 split fill', M, c))

# 17. The counter's past of (open, 0): (open, k) for every k, all open, all different.
for c in ('is', 'isnt'):
    for k in range(300):
        if counter(c, O, k + 1) != (O, k):
            fails.append(('17', c, k))

print('failures:', len(fails))
for f in fails[:10]:
    print(f)
