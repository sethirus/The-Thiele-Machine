"""Strip (chain) pebbling: price-list theorem, Knill/recipe functions, and an independent BFS.
Square 0 = x_0 (input, always available). Square i = x_i. S pennies (slots), M marks (paid removals)."""
import heapq, functools
from collections import deque

@functools.lru_cache(None)
def crow(S):
    """sorted price row c^S (length 2^(S-1))"""
    if S == 1:
        return (1,)
    prev = crow(S - 1)
    L = len(prev)  # 2^(S-2)
    out = [1]
    i = 1; j = 0  # i: next index in stream A (prev), j: next index in stream B (out[j]+prev[j])
    while len(out) < 2 * L:
        a = prev[i] if i < L else None
        b = out[j] + prev[j] if j < L and j < len(out) else None
        if b is None or (a is not None and a <= b):
            out.append(a); i += 1
        else:
            out.append(b); j += 1
    return tuple(out)

def chat(S):
    r = list(crow(S)); r[0] = 2; return r

def price_reach(N, S, M):
    """least ticks to reach square N with S pennies, <=M marks; None if infeasible"""
    if S == 1:
        return 1 if N == 1 else None
    P = [x for s in range(1, S + 1) for x in crow(s)] + chat(S - 1) * M
    if N > len(P):
        return None
    return sum(sorted(P)[:N])

def price_clean(N, S, M):
    if S == 1:
        return 1 if N == 1 else None
    P = list(crow(S)) + chat(S - 1) * M
    if N > len(P):
        return None
    return sum(sorted(P)[:N])

def reach_wall(S, M):
    return 1 if S == 1 else 2 ** S - 1 + M * 2 ** (S - 2)

def clean_wall(S, M):
    return 1 if S == 1 else 2 ** (S - 1) + M * 2 ** (S - 2)

def min_marks(N, S, clean=False):
    if S == 1:
        return 0 if N == 1 else None
    w0 = clean_wall(S, 0) if clean else reach_wall(S, 0)
    if N <= w0:
        return 0
    q = 2 ** (S - 2)
    return -(-(N - w0) // q)

def bfs(N, S, M, clean=False, want_play=False):
    """independent exact search: least ticks from empty board to (reach: N held | clean: board == {N})."""
    goal_full = 1 << (N - 1)
    start = (0, 0)
    dist = {start: 0}; par = {start: None}
    dq = deque([start])
    while dq:
        st = dq.popleft(); b, m = st
        if (b == goal_full) if clean else (b >> (N - 1)) & 1:
            if not want_play:
                return dist[st]
            moves = []
            while par[st] is not None:
                st, mv = par[st]; moves.append(mv)
            return dist[(b, m)], moves[::-1]
        cnt = bin(b).count('1')
        for j in range(1, N + 1):
            bit = 1 << (j - 1)
            pred = (j == 1) or ((b >> (j - 2)) & 1)
            if b & bit:
                nm = m + (0 if pred else 1)
                if nm > M: continue
                nst = (b ^ bit, nm); mv = (j, 'lift' if pred else 'wipe')
            else:
                if not pred or cnt >= S: continue
                nst = (b | bit, m); mv = (j, 'place')
            if nst not in dist:
                dist[nst] = dist[st] + 1; par[nst] = (st, mv); dq.append(nst)
    return None

# recipe (Knill F, G, K, H) from room_time_erasure.tex Appendix A
INF = float('inf')
@functools.lru_cache(None)
def F(n, S):
    if n == 0: return 0
    if S < 1: return INF
    if n == 1: return 1
    if S < 2: return INF
    return min(F(m, S) + F(m, S - 1) + F(n - m, S - 1) for m in range(1, n))
@functools.lru_cache(None)
def G(n, S):
    if n == 0: return 0
    if S < 1: return INF
    return min(F(m, S) + G(n - m, S - 1) for m in range(1, n + 1))
@functools.lru_cache(None)
def K(a, S, M):
    # min over k<=M rounds: F(a0,S) + sum (F(g_j,S-1)+1)
    best = F(a, S)
    if M > 0:
        for g in range(1, a):
            best = min(best, K(a - g, S, M - 1) + F(g, S - 1) + 1)
    return best
def H(n, S, M):
    return min(K(a, S, M) + G(n - a, S - 1) for a in range(1, n + 1))

if __name__ == '__main__':
    print('c rows', [crow(s) for s in range(1, 5)])
    bad = 0; checked = 0
    for S in range(1, 6):
        for M in range(0, 4):
            for N in range(1, 17):
                pr, pc = price_reach(N, S, M), price_clean(N, S, M)
                br = bfs(N, S, M); bc = bfs(N, S, M, clean=True)
                hr = H(N, S, M); kc = K(N, S, M)
                hr = None if hr == INF else hr; kc = None if kc == INF else kc
                checked += 1
                if not (pr == br == hr and pc == bc == kc):
                    bad += 1; print('MISMATCH', N, S, M, pr, br, hr, pc, bc, kc)
                # walls
                assert (br is not None) == (N <= reach_wall(S, M)), (N, S, M)
                assert (bc is not None) == (N <= clean_wall(S, M)), (N, S, M)
    print('strip checks', checked, 'mismatches', bad)
