"""Checks of the countable claims in chapter twenty-two of the book: pennies on a strip.

Squares 1, 2, 3, ... with square 0 always held. A penny goes on square k only while square k - 1
holds one; it comes off square k for nothing while square k - 1 holds one, and otherwise coming off
is a merge. S pennies, M merges, every move one tick. The checks try every small case by searching
the whole game."""
from collections import deque
from math import comb
fails = []

def moves(state, S, cap):
    """(next state, is merge, is placement) for every legal move from a bitmask state"""
    n = bin(state).count("1")
    for i in range(1, cap + 1):
        bit = 1 << (i - 1)
        prev = (i == 1) or (state >> (i - 2)) & 1
        if state & bit:
            yield state ^ bit, not prev, False
        elif prev and n < S:
            yield state | bit, False, True

def farthest(S, cap, mmax):
    """farthest square ever held, for each merge budget 0..mmax (0-1 breadth-first search on merges)"""
    dist = {0: 0}; dq = deque([0])
    while dq:
        s = dq.popleft(); d = dist[s]
        for t, merge, _ in moves(s, S, cap):
            nd = d + merge
            if t not in dist or nd < dist[t]:
                dist[t] = nd
                (dq.append if merge else dq.appendleft)(t)
    best = [0] * (mmax + 1)
    for s, d in dist.items():
        if d <= mmax:
            top = s.bit_length()
            for m in range(d, mmax + 1):
                best[m] = max(best[m], top)
    return best

def fewest_ticks(S, cap, mmax):
    """T[M][N]: fewest ticks until square N first holds a penny, with at most M merges"""
    T = [[None] * (cap + 1) for _ in range(mmax + 1)]
    dist = {(0, 0): 0}; dq = deque([(0, 0)])
    while dq:
        s, m = dq.popleft(); d = dist[(s, m)]; top = s.bit_length()
        if top:
            for mm in range(m, mmax + 1):
                if T[mm][top] is None or d < T[mm][top]: T[mm][top] = d
        for t, merge, _ in moves(s, S, cap):
            nm = m + merge
            if nm > mmax or (t, nm) in dist: continue
            dist[(t, nm)] = d + 1; dq.append((t, nm))
    return T

# ---------------- the space-merge law: N_max(S, M) = 2^S - 1 + M 2^(S-2) ----------------
for S, cap, mmax in [(2, 12, 6), (3, 24, 6), (4, 40, 5), (5, 48, 2)]:
    best = farthest(S, cap, mmax)
    for M in range(mmax + 1):
        want = 2 ** S - 1 + M * 2 ** (S - 2)
        if best[M] != want: fails.append(f"reach S={S} M={M}: {best[M]} vs {want}")
        if best[M] >= cap: fails.append(f"cap too small S={S} M={M}")
# one penny: square 1 and no further, however many merges (coming off square 1 is never a merge)
if farthest(1, 6, 4) != [1] * 5: fails.append("one penny")
# merges needed: the least M with N <= N_max(S, M) is ceil((N - 2^S + 1) / 2^(S-2))
for S in (2, 3, 4):
    for N in range(1, 2 ** S + 4 * 2 ** (S - 2)):
        need = max(0, -(-(N - 2 ** S + 1) // 2 ** (S - 2)))
        best = farthest(S, N + 1, need + 1)
        if not (best[need] >= N and (need == 0 or best[need - 1] < N)): fails.append(f"least merges S={S} N={N}")

# ---------------- time: T >= 2N - S always; T = 2N - S exactly up to S(S+1)/2 + (S-1) M ----------------
for S, cap, mmax in [(2, 12, 6), (3, 20, 5), (4, 31, 4)]:
    T = fewest_ticks(S, cap, mmax)
    for M in range(mmax + 1):
        nlin = S * (S + 1) // 2 + (S - 1) * M
        nmax = 2 ** S - 1 + M * 2 ** (S - 2)
        for N in range(1, min(cap, nmax) + 1):
            t = T[M][N]
            if t is None: fails.append(f"unreachable S={S} M={M} N={N}"); continue
            if t < 2 * N - S: fails.append(f"too fast S={S} M={M} N={N}")
            if N >= S and N <= nlin and t != 2 * N - S: fails.append(f"pace S={S} M={M} N={N}: {t}")
            if N > nlin and t == 2 * N - S: fails.append(f"pace beyond the wall S={S} M={M} N={N}")
        if nmax < cap and T[M][nmax + 1] is not None: fails.append(f"beyond N_max S={S} M={M}")
    # the fewest ticks to the wall, as the chapter reports them
    walls = {2: lambda M: 2 * (3 + M) - 2, 3: lambda M: 13 + 4 * M, 4: lambda M: 38 + 10 * M}
    for M in range(mmax + 1):
        nmax = 2 ** S - 1 + M * 2 ** (S - 2)
        if nmax <= cap and T[M][nmax] != walls[S](M): fails.append(f"wall time S={S} M={M}: {T[M][nmax]}")
    # between the walls: the cost of the next square never falls, and four ticks a square ends at
    # C(S+1, 3) + S + (C(S-1, 2) + 1) M
    for M in range(mmax + 1):
        nmax = 2 ** S - 1 + M * 2 ** (S - 2)
        if nmax > cap: continue
        cost = {N: T[M][N] - T[M][N - 1] for N in range(2, nmax + 1)}
        if any(cost[N] > cost[N + 1] for N in range(2, nmax)): fails.append(f"the staircase steps down S={S} M={M}")
        nlin = S * (S + 1) // 2 + (S - 1) * M
        four = comb(S + 1, 3) + S + (comb(S - 1, 2) + 1) * M
        for N in range(nlin + 1, nmax + 1):
            if (cost[N] == 4) != (N <= four): fails.append(f"four-tick stretch S={S} M={M} N={N}")

# ---------------- the merge-free game: Bennett's (3^S - 1)/2 ticks reach 2^S - 1, and fewer do from S = 4 ----------------
for S, cap in [(2, 3), (3, 7), (4, 15), (5, 31)]:
    T = fewest_ticks(S, cap, 0)
    bennett = (3 ** S - 1) // 2
    if T[0][cap] > bennett: fails.append(f"slower than Bennett S={S}")
    if S >= 4 and T[0][cap] >= bennett: fails.append(f"not faster than Bennett S={S}")
    if S <= 3 and T[0][cap] != bennett: fails.append(f"Bennett not optimal S={S}")
    # the staircase the chapter reports for five pennies: 2 ticks a square to 15, 4 to 25, 6 to 28, 8 to 30, 10 for 31
    if S == 5 and [T[0][N] for N in (15, 25, 28, 30, 31)] != [25, 65, 83, 99, 109]: fails.append("staircase S=5")

# ---------------- the ceiling for every S: the wall number of a board ----------------
# Read a board from its farthest penny down, with p pennies in hand. A penny is pinned when the pennies
# below it, playing with one penny fewer, cannot reach the square on its left for free. The free reach is
# 2^p - 1 with nothing pinned and c + 2^(p - q) - 1 with q pinned pennies, the highest on c.
from functools import lru_cache
from itertools import combinations
import random

@lru_cache(maxsize=None)
def pinned(board, p):
    """(pinned pennies, free reach) of an increasing tuple of squares held under a budget of p pennies"""
    if not board: return (), 2 ** p - 1
    top, rest = board[-1], board[:-1]
    below, reach = pinned(rest, p - 1)
    if reach >= top - 1: return pinned(rest, p)
    return below + (top,), top + 2 ** (p - 1 - len(below)) - 1

def wall(board, S):
    pins, _ = pinned(board, S)
    if not pins: return 2 ** S - 1
    if len(pins) == 1: return pins[0] + 2 ** (S - 1) - 1
    return max(2 ** S - 1, pins[-1] + 2 ** (S - 2) - 1)

def check_wall_number(board, S, top_square):
    """the three facts on one board; returns the largest rise of the wall number at a merge"""
    w, held, n, rise_max = wall(board, S), set(board), len(board), 0
    if w < 2 ** S - 1 or w < pinned(board, S)[1]: fails.append(f"wall number too small S={S} {board}")
    if board and pinned(board, S)[1] < board[-1]: fails.append(f"free reach short of a penny S={S} {board}")
    for k in range(1, top_square + 2):
        left = k == 1 or k - 1 in held
        if k not in held and left and n < S and wall(tuple(sorted(held | {k})), S) != w:
            fails.append(f"a placement moved the wall number S={S} {board} k={k}")
        if k in held:
            rise = wall(tuple(x for x in board if x != k), S) - w
            if left and rise != 0: fails.append(f"a free removal moved the wall number S={S} {board} k={k}")
            if rise > 2 ** (S - 2): fails.append(f"a removal moved the wall number too far S={S} {board} k={k}")
            if not left: rise_max = max(rise_max, rise)
    return rise_max

# every board of up to S pennies on a strip that runs two marks past the wall
for S, cap in [(2, 6), (3, 12), (4, 24)]:
    best = 0
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            best = max(best, check_wall_number(board, S, cap))
    if best != 2 ** (S - 2): fails.append(f"a merge never moves the wall number its full step S={S}: {best}")
# boards drawn at random for more pennies, the same every run
rng = random.Random(22)
for S, cap, draws in [(5, 60, 6000), (6, 110, 4000), (7, 200, 3000), (8, 380, 2000)]:
    for _ in range(draws):
        board = tuple(sorted(rng.sample(range(1, cap + 1), rng.randint(1, S))))
        check_wall_number(board, S, cap)
# the free reach is what a search of the merge-free game finds: free moves are reversible, so the boards
# fall into classes, and the farthest square of a board's class is its free reach (cut off at the strip's end)
# and the pinned pennies name the class: one pinned set to a class, the pinned board itself in it
def squares(state): return tuple(i + 1 for i in range(state.bit_length()) if state >> i & 1)
for S, cap in [(2, 8), (3, 14), (4, 20)]:
    seen, named = {}, set()
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            start = sum(1 << (i - 1) for i in board)
            if start in seen: continue
            group, dq, far = {start}, deque([start]), 0
            while dq:
                s = dq.popleft(); far = max(far, s.bit_length())
                for t, merge, _ in moves(s, S, cap):
                    if not merge and t not in group: group.add(t); dq.append(t)
            for s in group: seen[s] = far
            pins = {pinned(squares(s), S)[0] for s in group}
            if len(pins) != 1: fails.append(f"a free move changed the pinned pennies S={S} {board}")
            name = pins.pop()
            if name in named: fails.append(f"two classes with the same pinned pennies S={S} {name}")
            named.add(name)
            if far < cap and sum(1 << (i - 1) for i in name) not in group:
                fails.append(f"a board that cannot be walked to its pinned pennies S={S} {board}")
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            start = sum(1 << (i - 1) for i in board)
            if seen[start] != min(cap, pinned(board, S)[1]): fails.append(f"free reach S={S} {board}")

print("failures:", len(fails))
for f in fails[:20]: print("  ", f)
