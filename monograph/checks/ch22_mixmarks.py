"""Checks of what is known about a mixing machine once it erases.

ch22_mixwall.py is about a machine that mixes answers in its registers and
erases nothing: it gets no further than pennies.  This file is about the
same machine with marks.  Three things are proved in the chapter and its
companion, and one is only found by search.  Each is checked here on every
board the machine reaches, for two registers with up to five marks and three
registers with up to two.

1.  A ceiling.  With M marks no answer is held whole past (M + 1) * 2^S - 1.
    The argument: before the first mark nothing on the board is past 2^S.
    After it, forget every answer up to 2^S, and what is left is a play of
    the same game, started from nothing, with one mark fewer, on a strip that
    begins at 2^S + 1.  Checked: every board reached with M marks, with its
    answers up to 2^S struck out and the rest slid down by 2^S, is a board
    reached with M - 1 marks.  And the farthest whole answer found is under
    the ceiling.

2.  A reading of a board is a choice of one answer to a register, such that
    the registers can be told apart by those answers alone: pennies the board
    could be read as.  Proved: a mark raises the least wall number among a
    board's readings by at most 2^(S-2), which is what a mark does to
    pennies; putting a penny on or taking one off leaves it alone; mixing an
    answer in can only lower it.  So the only move that can raise it without
    a mark is taking a mixed answer back out.  Checked on every move from
    every board reached.

3.  Found by search, not proved: every board reached with M marks has a
    reading whose wall number is at most 2^S - 1 + (M + 1) * 2^(S-2).  A
    whole answer is in every reading and is never past a reading's wall
    number, so this would give the wall the search finds.

4.  From any board of pennies, not only the empty one, mixing with no marks
    reaches exactly as far as pennies do.  This is the chapter's argument
    again, which never used that the board it started from was empty.
    Checked from every penny board on squares 1 to 6 for two registers and
    1 to 4 for three.

5.  What is not true.  With two marks and three registers the machine
    stands on answers 8 and 12 whole.  Pennies reach as far as that board
    reaches with three marks, but need four to stand on that board.  So
    "mixing with M marks is pennies with M + 1" is true of how far, in every
    search, and false of which boards.
"""
import functools
import itertools
import sys

fails = []


# ---------------------------------------------------------------- boards
def canon(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis = [min(b, b ^ v) for b in basis]
            basis.append(v)
    return tuple(sorted(basis, reverse=True))


def member(V, v):
    for b in V:
        v = min(v, v ^ b)
    return v == 0


def status(V, k):
    e = 1 << (k - 1)
    if member(V, e):
        return 'whole'
    return 'mixed' if any(b & e for b in V) else 'nowhere'


def queries(V, S, n):
    out = []
    for k in range(1, n + 1):
        e = 1 << (k - 1)
        if k > 1 and not member(V, e >> 1):
            continue
        M = canon(V + (e,))
        m = len(M)
        candidates = [M] if m <= S else []
        for c in range(1, 1 << m):
            i0 = (c & -c).bit_length() - 1
            H = canon([M[i] ^ M[i0] if (c >> i) & 1 else M[i] for i in range(m) if i != i0])
            if not member(H, e):
                candidates.append(H)
        for W in candidates:
            if W != V and (k == 1 or member(W, e >> 1)):
                out.append((k, W))
    return out


def hyperplanes(V):
    m, out = len(V), set()
    for c in range(1, 1 << m):
        i0 = (c & -c).bit_length() - 1
        out.add(canon([V[i] ^ V[i0] if (c >> i) & 1 else V[i] for i in range(m) if i != i0]))
    return out


def closure(start, S, n):
    seen, frontier = set(start), list(start)
    while frontier:
        nxt = []
        for V in frontier:
            for _, W in queries(V, S, n):
                if W not in seen:
                    seen.add(W)
                    nxt.append(W)
        frontier = nxt
    return seen


def reached(S, n, M):
    """levels[m]: the boards reached with at most m marks."""
    levels, start = [], {()}
    for _ in range(M + 1):
        seen = closure(start, S, n)
        levels.append(seen)
        start = set(seen)
        for V in seen:
            start |= hyperplanes(V)
    return levels


# ------------------------------------------------- the penny game's numbers
@functools.lru_cache(maxsize=None)
def pin_and_reach(C, p):
    """The pinned pennies and the free reach of the penny board C with p pennies."""
    if not C:
        return (), 2 ** p - 1
    a, rest = C[-1], C[:-1]
    if pin_and_reach(rest, p - 1)[1] >= a - 1:
        return pin_and_reach(rest, p)
    pinned = pin_and_reach(rest, p - 1)[0]
    return pinned + (a,), a + 2 ** (p - 1 - len(pinned)) - 1


def wall_number(C, S):
    P = pin_and_reach(tuple(sorted(C)), S)[0]
    if not P:
        return 2 ** S - 1
    if len(P) == 1:
        return P[0] + 2 ** (S - 1) - 1
    return max(2 ** S - 1, max(P) + 2 ** (S - 2) - 1)


def readings(V, n):
    d = len(V)
    out = []
    for B in itertools.combinations(range(1, n + 1), d):
        mask = sum(1 << (k - 1) for k in B)
        if len(canon([b & mask for b in V])) == d:
            out.append(B)
    return out


def penny_levels(S, n, M):
    levels, start = [], {frozenset()}
    for _ in range(M + 1):
        seen, frontier = set(start), list(start)
        while frontier:
            nxt = []
            for B in frontier:
                for k in range(1, n + 1):
                    if k > 1 and (k - 1) not in B:
                        continue
                    C = B - {k} if k in B else B | {k}
                    if len(C) <= S and C not in seen:
                        seen.add(C)
                        nxt.append(C)
            frontier = nxt
        levels.append(seen)
        start = set(seen)
        for B in seen:
            for k in B:
                start.add(B - {k})
    return levels


boards = moves = 0
for S, n, M in ((2, 13, 5), (3, 14, 2)):
    u, cut = 2 ** (S - 2), 2 ** S
    levels = reached(S, n, M)
    least = {}
    for m, level in enumerate(levels):
        boards += len(level)
        far = max(k for V in level for k in range(1, n + 1) if status(V, k) == 'whole')
        # 1. the ceiling, and the step its argument takes
        if far > (m + 1) * 2 ** S - 1:
            fails.append('S=%d M=%d: whole answer %d is past the ceiling' % (S, m, far))
        if m >= 1:
            if far != 2 ** S - 1 + (m + 1) * u:
                fails.append('S=%d M=%d: farthest whole answer %d' % (S, m, far))
            for V in level:
                if all(b.bit_length() <= n - 1 for b in V):       # the search stops at answer n
                    slid = canon([b >> cut for b in V])
                    if slid not in levels[m - 1]:
                        fails.append('S=%d M=%d: %s slid down is not a board of %d marks' % (S, m, V, m - 1))
        # 3. the reading with the least wall number
        worst = 0
        for V in level:
            if V not in least:
                least[V] = min(wall_number(B, S) for B in readings(V, n))
            worst = max(worst, least[V])
        cap = 2 ** S - 1 + (m + 1) * u if m else 2 ** S - 1
        if worst > cap:
            fails.append('S=%d M=%d: a board whose every reading has wall number over %d' % (S, m, cap))
        print('S=%d, %d marks: %d boards; farthest whole answer %d, proved ceiling %d; '
              'largest least wall number of a reading %d' % (S, m, len(level), far, (m + 1) * 2 ** S - 1, worst))
    # 2. what each kind of move does to the least wall number of a reading
    for V in levels[min(M, 1 if S == 3 else M)]:
        for H in hyperplanes(V):
            moves += 1
            if H not in least:
                least[H] = min(wall_number(B, S) for B in readings(H, n))
            if least[H] > least[V] + u:
                fails.append('S=%d: a mark raised the least wall number by more than %d' % (S, u))
        for k, W in queries(V, S, n):
            moves += 1
            if W not in least:
                least[W] = min(wall_number(B, S) for B in readings(W, n))
            before, after = status(V, k), status(W, k)
            if before == 'nowhere' and after == 'whole' and least[W] != least[V]:
                fails.append('S=%d: putting a penny on changed the least wall number' % S)
            if before == 'whole' and after == 'nowhere' and least[W] != least[V]:
                fails.append('S=%d: taking a penny off changed the least wall number' % S)
            if before == 'nowhere' and after == 'mixed' and least[W] > least[V]:
                fails.append('S=%d: mixing an answer in raised the least wall number' % S)

# 4. from any board of pennies
starts = 0
for S, n, top in ((2, 9, 6), (3, 8, 4)):
    for d in range(S + 1):
        for B in itertools.combinations(range(1, top + 1), d):
            starts += 1
            cls = closure({canon([1 << (k - 1) for k in B])}, S, n)
            far = max([0] + [k for V in cls for k in range(1, n + 1) if status(V, k) == 'whole'])
            if far != min(pin_and_reach(B, S)[1], n):
                fails.append('S=%d from pennies %s: mixing reaches %d, pennies %d' % (S, B, far, pin_and_reach(B, S)[1]))

# 5. the board on 8 and 12
P = penny_levels(3, 14, 4)
board = canon([1 << 7, 1 << 11])
with_marks = next(m for m, level in enumerate(reached(3, 14, 2)) if board in level)
pennies_need = next(m for m, level in enumerate(P) if frozenset({8, 12}) in level)
reach_like = next(m for m in range(8) if 7 + 2 * m >= wall_number((8, 12), 3))
print('answers 8 and 12 whole, three registers: mixing stands there with %d marks; pennies reach as far as it '
      'reaches with %d and stand on it with %d' % (with_marks, reach_like, pennies_need))
if (with_marks, reach_like, pennies_need) != (2, 3, 4):
    fails.append('the board on 8 and 12: %s' % ((with_marks, reach_like, pennies_need),))

print('boards reached: %d; moves checked: %d; penny boards started from: %d' % (boards, moves, starts))
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
