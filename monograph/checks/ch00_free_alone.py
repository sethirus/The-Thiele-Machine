"""Exhaustive checks of ch00_free_alone.v on small cases: can a point shut for free?

The chapter's rules are taken as given here, as on the page: the point is open, shut as
the point, or shut as not the point; once shut it stays shut the way it shut; a whole is
the point and an outside stepping together, and it never forgets when no two of its
states land on one.  The five answers are checked in order: alone and able to lose
things, going in shuts for nothing; alone and losing nothing, it never shuts; beside
an outside, the forgotten road is kept outside; beside a finite outside of 1, 2 or 3
states, no whole that never forgets moves the point like going in; and beside the whole
numbers, the keep rule never forgets and moves like going in (checked on the first 300
numbers).
"""
from itertools import product, permutations
O, I, N = 'open', 'shut as the point', 'shut as not the point'
S = [O, I, N]
def close(s, c): return s if s != O else (I if c == 'is' else N)
fails = []
# 1. alone, able to lose: going in obeys, settles, and lands open and shut on one
if not (close(O,'is') == close(I,'is') == I): fails.append('1')
# 2. alone, losing nothing: every rule-obeying step that never forgets leaves open open
for img in product(S, repeat=3):
    f = dict(zip(S, img))
    if all(f[s] == s for s in (I, N)) and len(set(img)) == 3 and f[O] != O:
        fails.append(('2', img))
# 3. every whole that never forgets keeps the forgotten road outside (outside of size 1..2)
for k in (1, 2):
    W = [(s, e) for s in S for e in range(k)]
    for perm in permutations(W):
        G = dict(zip(W, perm))
        for e in range(k):
            for s, t in product(S, S):
                if s != t and G[(s,e)][0] == G[(t,e)][0] and G[(s,e)][1] == G[(t,e)][1]:
                    fails.append(('3', k))
# 4. a finite outside runs out: no whole that never forgets moves the point like going in
for k in (1, 2, 3):
    W = [(s, e) for s in S for e in range(k)]
    for c in ('is', 'isnt'):
        for outs in product(range(k), repeat=len(W)):
            G = {w: (close(w[0], c), o) for w, o in zip(W, outs)}
            if len(set(G.values())) == len(W):
                fails.append(('4', k, c))
# 5. with endless room outside: the doubling rule never forgets and moves like going in
def keep(c, s, n):
    if s == O: return (close(O, c), 2*n+1)
    if (s == I and c == 'is') or (s == N and c == 'isnt'): return (s, 2*n)
    return (s, n)
for c in ('is', 'isnt'):
    seen = {}
    for s in S:
        for n in range(300):
            y = keep(c, s, n)
            if y[0] != close(s, c): fails.append(('5 move', c, s, n))
            if y in seen: fails.append(('5 forgets', c, s, n, seen[y]))
            seen[y] = (s, n)
print('failures:', len(fails))
for f in fails[:10]: print(f)
