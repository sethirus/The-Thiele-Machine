"""Checks of the lemmas in the proof of E (../decomposition.md, section 4).

Notation: c^S the book's clean price row (|c^S| = 2^(S-1)), chat^S the same row with its 1 raised
to 2, P_S = c^1 + ... + c^S (multiset union), Sum_k[X] the sum of the k cheapest tags of X
(infinite if X has fewer than k).  The book's laws (rows T14 and T18, Coq for every S, M, N):
R0(k, S) = Sum_k[P_S] and Cl(a, S, M) = Sum_a[c^S + M chat^(S-1)].  Phi(n, S, M) is formula E.

  0. the pile facts used: c^(S-1) is a sub-multiset of c^S; c^S has exactly one 1, its least
     tag; so chat^(S-2) is a sub-multiset of chat^(S-1) and Sum_j[chat^S] = Sum_j[c^S] + 1 (j >= 1);
  1. tag form: Phi(n, S, M) = min(2 Sum_n[P_S], 1 + Sum_n[c^S + M chat^(S-1)],
                                  1 + Sum_n[c^S + (M-1) chat^(S-1) + 2 P_(S-1)])  (last for M >= 1);
  2. P1: Cl(m, S, x) + 1 + Phi(d, S-1, y) >= Phi(m + d, S, x + y + 1);
     P2: 2 Cl(m, S, 0) + Phi(d, S-1, y) >= Phi(m + d, S, y);
     D': Cl(j, k, 0) + 1 >= 2 R0(j, k)   (a corollary of B1; checked anyway);
  3. against exact search (strip_search.cpp, time mode): with opt the searched least settle
     time, the cut bound
        LB(n, S, M) = min over 1 <= m < n of min( Cl(m, S, x) + 1 + opt(n - m, S - 1, y), x + y <= M - 1;
                                                  2 Cl(m, S, 0) + opt(n - m, S - 1, y), y <= M )
     satisfies Phi(n, S, M) <= LB(n, S, M) <= opt(n, S, M), and opt = Phi.

  python3 verify_E_proof.py      # a few seconds
"""
import os, subprocess, sys, functools, tempfile
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'algebraic', 'chains'))
from strip import crow, chat, price_reach, price_clean
from collections import Counter

INF = float('inf')


def ssum(k, X):
    X = sorted(X)
    return INF if k > len(X) else sum(X[:k])


@functools.lru_cache(None)
def R0(n, S):
    if n == 0: return 0
    x = price_reach(n, S, 0); return INF if x is None else x


@functools.lru_cache(None)
def Cl(n, S, M):
    if n == 0: return 0
    x = price_clean(n, S, M); return INF if x is None else x


@functools.lru_cache(None)
def Phi(n, S, M):
    b = min(2 * R0(n, S), Cl(n, S, M) + 1)
    if M >= 1 and S >= 2:
        for a in range(1, n):
            b = min(b, Cl(a, S, M - 1) + 2 * R0(n - a, S - 1) + 1)
    return b


def P(S): return [x for s in range(1, S + 1) for x in crow(s)]


def sub(X, Y): return not (Counter(X) - Counter(Y))


def part0(Smax=12):
    bad = 0
    for S in range(2, Smax + 1):
        c, c1 = crow(S), crow(S - 1)
        bad += not sub(c1, c)
        bad += c.count(1) != 1 or min(c) != 1
        if S >= 3:
            bad += not sub(chat(S - 2), chat(S - 1))
        for j in range(1, len(c) + 1):
            bad += ssum(j, chat(S)) != ssum(j, c) + 1
        # the merge rule: c^S = c^(S-1) + sigma, sigma_i = c^S[i] + c^(S-1)[i]
        sig = [c[i] + c1[i] for i in range(len(c1))]
        bad += Counter(c) != Counter(list(c1) + sig)
    print('0. pile facts, S <= %d: failures %d' % (Smax, bad))
    return bad


def part1(Smax=8, Mmax=4):
    bad = n = 0
    for S in range(2, Smax + 1):
        for M in range(0, Mmax + 1):
            B = list(crow(S)) + chat(S - 1) * M
            C = list(crow(S)) + chat(S - 1) * (M - 1) + [2 * x for x in P(S - 1)] if M >= 1 else []
            for k in range(1, 2 ** S + M * 2 ** (S - 2) + 2):
                t = min(2 * ssum(k, P(S)), 1 + ssum(k, B), 1 + ssum(k, C) if M >= 1 else INF)
                n += 1; bad += t != Phi(k, S, M)
    print('1. tag form of Phi, S <= %d, M <= %d: %d cases, failures %d' % (Smax, Mmax, n, bad))
    return bad


def part2(Smax=8, Mmax=3):
    b1 = b2 = b3 = n1 = n2 = n3 = 0
    for S in range(2, Smax + 1):
        for x in range(0, Mmax + 1):
            for y in range(0, Mmax + 1):
                for m in range(1, 2 ** (S - 1) + x * 2 ** max(S - 2, 0) + 1):
                    cm = Cl(m, S, x)
                    if cm == INF: continue
                    for d in range(1, 2 ** (S - 1) + y * 2 ** max(S - 3, 0) + 2):
                        f = Phi(d, S - 1, y)
                        if f == INF: continue
                        n1 += 1; b1 += cm + 1 + f < Phi(m + d, S, x + y + 1)
                        if x == 0:
                            n2 += 1; b2 += 2 * cm + f < Phi(m + d, S, y)
    for k in range(1, 13):
        for j in range(1, 2 ** (k - 1) + 1):
            n3 += 1; b3 += Cl(j, k, 0) + 1 < 2 * R0(j, k)
    print("2. P1: %d cases, failures %d; P2: %d cases, failures %d; D': %d cases, failures %d"
          % (n1, b1, n2, b2, n3, b3))
    return b1 + b2 + b3


SEARCH = {2: (28, 8), 3: (28, 6), 4: (28, 5), 5: (28, 4)}   # S: (largest n, largest M)


def part3():
    d = tempfile.mkdtemp()
    exe = os.path.join(d, 'strip_search')
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(here, 'strip_search.cpp')], check=True)
    opt = {}
    for S, (nmax, Mmax) in SEARCH.items():
        for n in range(1, nmax + 1):
            out = subprocess.run([exe, 'time', str(S), str(n), str(Mmax)], capture_output=True, text=True,
                                 check=True).stdout.split()
            for M, t in enumerate(out):
                opt[n, S, M] = INF if int(t) < 0 else int(t)
    for n in range(1, 40):
        for M in range(0, 9):
            opt[n, 1, M] = 2 if n == 1 else INF
    bad = cases = 0
    for S, (nmax, Mmax) in SEARCH.items():
        for n in range(1, nmax + 1):
            for M in range(0, Mmax + 1):
                lb = INF
                for m in range(1, n):
                    d_ = n - m
                    for x in range(0, M):
                        for y in range(0, M - x):
                            if (d_, S - 1, y) in opt:
                                lb = min(lb, Cl(m, S, x) + 1 + opt[d_, S - 1, y])
                    for y in range(0, M + 1):
                        if (d_, S - 1, y) in opt:
                            lb = min(lb, 2 * Cl(m, S, 0) + opt[d_, S - 1, y])
                o, f = opt[n, S, M], Phi(n, S, M)
                cases += 1
                if S - 1 not in SEARCH and S - 1 != 1:
                    continue
                if not (f <= lb <= o and o == f) and not (n == 1):
                    bad += 1; print('FAIL', n, S, M, 'Phi', f, 'cut bound', lb, 'search', o)
                if n == 1 and o != f:
                    bad += 1; print('FAIL', n, S, M, f, o)
    print('3. cut bound against strip_search, S <= %d: %d cases, failures %d' % (max(SEARCH), cases, bad))
    return bad


if __name__ == '__main__':
    fails = part0() + part1() + part2() + part3()
    print('all ok' if not fails else 'FAILURES')
    sys.exit(1 if fails else 0)
