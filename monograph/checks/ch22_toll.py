"""Checks of the countable claims in chapter twenty-two of the book: pennies on a strip.

Squares 1, 2, 3, ... with square 0 always held. A penny goes on square k only while square k - 1
holds one; it comes off square k for nothing while square k - 1 holds one, and otherwise coming off
is a merge. S pennies, M merges, every move one tick. The checks try every small case by searching
the whole game."""
from collections import deque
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

# ---------------- the merge-free game: Bennett's (3^S - 1)/2 ticks reach 2^S - 1, and fewer do from S = 4 ----------------
for S, cap in [(2, 3), (3, 7), (4, 15), (5, 31)]:
    T = fewest_ticks(S, cap, 0)
    bennett = (3 ** S - 1) // 2
    if T[0][cap] > bennett: fails.append(f"slower than Bennett S={S}")
    if S >= 4 and T[0][cap] >= bennett: fails.append(f"not faster than Bennett S={S}")
    if S <= 3 and T[0][cap] != bennett: fails.append(f"Bennett not optimal S={S}")

print("failures:", len(fails))
for f in fails[:20]: print("  ", f)
