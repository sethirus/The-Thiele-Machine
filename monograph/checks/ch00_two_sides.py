"""Exhaustive checks of ch00_two_sides.v on small cases: the way in.

A whole is what shows at the edge and a level under it for every whole number.  Here
wholes are cut to a fixed depth so every case can be listed: going in takes a whole of
depth d to a whole of depth d + 1, the edge taking its step and the whole as it was
going one level in.  Checked in order: at the edge the point moves like going in; no
two wholes land on one, for either way of shutting and every depth up to 4; what is in
afterwards is the whole as it was; k ticks send what was there k levels in; a shut edge
stays shut the way it shut, and an open edge never comes back; with the way in stopped
(an inside with 1, 2 or 3 ways to be) every step that moves the point like going in
lands two on one; the same for every step on 2 or 3 states that lands two on one,
beside an inside with 1 or 2 ways; a single number beside the point keeps the road when it steps differently from each
way the point was (checked on the first 300 numbers); and on the page's own picture, a
dot with the dots it has closed over, going in never lands two on one, always holds one
more dot, and never arrives at an open dot.
"""
from itertools import product
O, I, N = 'open', 'shut as the point', 'shut as not the point'
S = [O, I, N]
def close(s, c): return s if s != O else (I if c == 'is' else N)
def go_in(x, c): return (close(x[0], c),) + x          # the edge steps; the whole goes one level in
fails = []
for c in ('is', 'isnt'):
    for d in range(1, 5):
        seen = {}
        for x in product(S, repeat=d):
            y = go_in(x, c)
            # 1. at the edge it moves like going in
            if y[0] != close(x[0], c): fails.append(('1', c, x))
            # 2. no two wholes land on one
            if y in seen: fails.append(('2', c, x, seen[y]))
            seen[y] = x
            # 3. what is in afterwards is the whole as it was
            if y[1:] != x: fails.append(('3', c, x))
            # 4. k ticks, k levels in; 5. shut stays shut, open never comes back
            z = x
            for k in range(1, 4):
                z = go_in(z, c)
                if z[k:] != x: fails.append(('4', c, x, k))
                if x[0] != O and z[0] != x[0]: fails.append(('5 stays', c, x, k))
                if z[0] == O: fails.append(('5 open again', c, x, k))
# 6. the way in stopped: the point beside an inside with k ways to be
for k in (1, 2, 3):
    W = [(s, b) for s in S for b in range(k)]
    for c in ('is', 'isnt'):
        for ins in product(range(k), repeat=len(W)):
            G = {w: (close(w[0], c), b) for w, b in zip(W, ins)}
            if len(set(G.values())) == len(W): fails.append(('6', k, c, ins))
# 7. any step on 2 or 3 states that lands two on one, beside an inside with k ways to be
for n in (2, 3):
    A = list(range(n))
    for img in product(A, repeat=n):
        if len(set(img)) == n: continue                 # this step forgets nothing
        for k in (1, 2):
            W = [(a, b) for a in A for b in range(k)]
            for ins in product(range(k), repeat=len(W)):
                G = {w: (img[w[0]], b) for w, b in zip(W, ins)}
                if len(set(G.values())) == len(W): fails.append(('7', n, img, k))
# 8. a bare count keeps the road
code = {O: 0, I: 1, N: 2}
for c in ('is', 'isnt'):
    seen = {}
    for s in S:
        for m in range(300):
            y = (close(s, c), 3 * m + code[s])
            if y in seen: fails.append(('8', c, s, m, seen[y]))
            seen[y] = (s, m)
# 9. the page's own picture: a dot and the dots it has closed over, newest first
def closes_over(w, c): return (close(w[0], c), (w[0],) + w[1])
for c in ('is', 'isnt'):
    seen = {}
    for d in range(0, 4):
        for dot in S:
            for kept in product(S, repeat=d):
                w = (dot, kept); y = closes_over(w, c)
                if y in seen: fails.append(('9 two on one', c, w, seen[y]))
                seen[y] = w
                if len(y[1]) != len(kept) + 1 or y == w: fails.append(('9 not new', c, w))
                if y[0] == O: fails.append(('9 arrives open', c, w))
print('failures:', len(fails))
for f in fails[:10]: print(f)
