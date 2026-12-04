"""Checks of the mixing machine against the clock, with nothing erased.

ch22_mixwall.py shows a machine that mixes and never erases gets no further
than pennies.  This file asks whether it gets there sooner.  The answer turns
on what is counted as a step, so three machines are searched, every play of
each, for two and three registers.

    plain    Registers hold mixes of answers.  A step adds answer k into one
             register while another register holds answer k-1 and nothing
             else (or k is 1).  Nothing else is allowed.
    paid     The same, and a register may also be added into another
             register, which counts as a step.
    free     The same, and adding a register into another costs nothing.

Found, and checked here against the penny game's own fewest ticks:

    plain and paid   no faster than pennies, for any answer up to the wall;
    free             no faster up to the wall at Turing's pace, S(S+1)/2,
                     and one step faster at answer 7 with three registers:
                     12 steps where pennies take 13.

Four registers are too big for the time the tests allow.  Run with --four to
search the plain machine for four registers (a minute or two): pennies' ticks
again, 1 2 3 4 6 8 10 12 14 16 20 24 28 32 38.  The free machine for four
registers is the search in ch22_xor_clock.cpp: 1 2 3 4 6 8 10 12 14 16 19 22
26 30 35, the same up to answer 10 and one to three steps faster after.  The
tests don't check those.
"""
import sys
from collections import deque

fails = []


def machine(S, n, adds):
    """Fewest steps to hold each answer alone in a register.  adds: None (plain), 1 (paid), 0 (free)."""
    start = tuple([0] * S)
    dist = {start: 0}
    dq = deque([start])
    while dq:
        R = dq.popleft()
        t = dist[R]
        nxt = []
        for k in range(1, n + 1):
            e = 1 << (k - 1)
            for j in range(S):
                if k == 1 or R[j] == e >> 1:
                    for i in range(S):
                        if i != j or k == 1:
                            Q = list(R)
                            Q[i] ^= e
                            nxt.append((tuple(sorted(Q)), 1))
                    break
        if adds is not None:
            for i in range(S):
                for j in range(S):
                    if i != j and R[j]:
                        Q = list(R)
                        Q[i] ^= R[j]
                        nxt.append((tuple(sorted(Q)), adds))
        for Q, c in nxt:
            if Q not in dist or dist[Q] > t + c:
                dist[Q] = t + c
                (dq.appendleft if c == 0 else dq.append)(Q)
    best = [None] * (n + 1)
    for R, t in dist.items():
        for r in R:
            if r and r & (r - 1) == 0:
                k = r.bit_length()
                if best[k] is None or t < best[k]:
                    best[k] = t
    return best[1:], len(dist)


def pennies(S, n):
    dist = {frozenset(): 0}
    dq = deque([frozenset()])
    best = [None] * (n + 1)
    while dq:
        B = dq.popleft()
        for k in B:
            if best[k] is None:
                best[k] = dist[B]
        for k in range(1, n + 1):
            if k > 1 and (k - 1) not in B:
                continue
            C = B - {k} if k in B else B | {k}
            if len(C) <= S and C not in dist:
                dist[C] = dist[B] + 1
                dq.append(C)
    return best[1:]


boards = 0
for S in (2, 3):
    n = 2 ** S - 1
    game = pennies(S, n)
    for adds, name in ((None, 'plain'), (1, 'paid'), (0, 'free')):
        steps, seen = machine(S, n, adds)
        boards += seen
        print('S=%d  %-5s  %s   pennies %s' % (S, name, steps, game))
        if name != 'free' and steps != game:
            fails.append('S=%d %s: not the pennies\' ticks' % (S, name))
        if name == 'free':
            pace = S * (S + 1) // 2
            if steps[:pace] != game[:pace]:
                fails.append('S=%d free: faster than pennies before the wall at Turing\'s pace' % S)
            if any(a > b for a, b in zip(steps, game)):
                fails.append('S=%d free: slower than pennies somewhere' % S)
            if S == 3 and (steps[6], game[6]) != (12, 13):
                fails.append('S=3 free: answer 7 takes %d, pennies %d' % (steps[6], game[6]))

if '--four' in sys.argv:
    game = pennies(4, 15)
    steps, seen = machine(4, 15, None)
    boards += seen
    print('S=4  plain  %s   pennies %s' % (steps, game))
    if steps != game:
        fails.append('S=4 plain: not the pennies\' ticks')

print('register settings searched: %d' % boards)
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
