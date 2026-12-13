"""Slot values Delta(h,S) = C(h,S) - C(h,S+1) of the clean clock, from the searched table of
tree-clock.md and the proved closed forms above the clean threshold (4N-1-2S up to N slots, 2N-1 from N on).

Checks, on every value that is known exactly (heights 0..5, all rooms; height 6 with 10, 11, 12 slots):
  CM  column monotonicity: Delta(i,S) <= Delta(i',S) for i < i' (both clocks finite at S)
  CV  convexity in room:   Delta(h,S+1) <= Delta(h,S) for S >= gamma(h)
and (GD) at heights 2..7:  Delta(j,gamma(k)) <= Delta(k,gamma(k)) for j < k, using C(6,10) = 1001,
C(6,11) = 783, C(6,12) = 723 (pbfs 6 11 root empty, pbfs 6 12 root empty) and, at height 7, the clean formula at 7 (G(7) >= Delta(6,11) + G(6)).
Also prints the rooms where (CV) and (CM) are not settled by the floors: since Delta(h,S) >= 2 below N slots and
Delta = 2 from the threshold theta(h) to N-1, (CV) is open only for gamma(h) <= S <= theta(h)-2 and (CM) for
i < i' only for gamma(i') <= S <= theta(i)-1.
Run: python3 slotvalues.py
"""
SEARCHED = {  # exhaustive search, tree-clock.md table (h: {S: C})
    1: {3: 5}, 2: {5: 17}, 3: {6: 53, 7: 45}, 4: {7: 155, 8: 115, 9: 105},
    5: {8: 429, 9: 339, 10: 295, 11: 261, 12: 241, 13: 225}, 6: {10: 1001, 11: 783, 12: 723}}
THRESH = {0: 1, 1: 3, 2: 5, 3: 7, 4: 9, 5: 13, 6: 19, 7: 27, 8: 37}   # clean thresholds (proved)
GAMMA = {0: 1, 1: 3, 2: 5, 3: 6, 4: 7, 5: 8, 6: 10, 7: 11, 8: 12}  # least clean room
INF = None

def C(h, S):
    N = 2 ** (h + 1) - 1
    if h == 0: return 1 if S >= 1 else INF
    if S >= N: return 2 * N - 1
    if S >= THRESH[h]: return 4 * N - 1 - 2 * S
    return SEARCHED.get(h, {}).get(S, INF)   # INF also when below the least room

def delta(h, S):
    a, b = C(h, S), C(h, S + 1)
    return None if a is None or b is None else a - b

bad = 0
# CM and CV on heights 0..6, rooms 1..200 (only exactly known values)
for S in range(1, 200):
    col = [(h, delta(h, S)) for h in range(0, 7) if delta(h, S) is not None]
    for (h1, d1), (h2, d2) in zip(col, col[1:]):
        if d1 > d2: bad += 1; print("CM fails at S=%d: Delta(%d)=%d > Delta(%d)=%d" % (S, h1, d1, h2, d2))
for h in range(1, 7):
    for S in range(GAMMA[h], 200):
        d1, d2 = delta(h, S), delta(h, S + 1)
        if d1 is not None and d2 is not None and d2 > d1:
            bad += 1; print("CV fails at h=%d S=%d: %d then %d" % (h, S, d1, d2))
print("CM and CV on every known value (heights 0..5, and 6 with 10..12 slots):", "hold" if not bad else "FAIL")
for h in range(1, 7):
    print("  h=%d: Delta(h,S) for S=%d..: %s" % (h, GAMMA[h], [delta(h, S) for S in range(GAMMA[h], THRESH[h] + 2)]))
# (GD) at heights 2..7
G = {k: delta(k, GAMMA[k]) for k in range(1, 6)}
G[6] = 1001 - 783            # exact: C(6,10) = 1001, C(6,11) = 783
G[7] = delta(6, 11) + G[6]  # lower bound: G(7) >= Delta(6,11) + G(6) by the clean formula at 7
for k in range(2, 8):
    lhs = [(j, delta(j, GAMMA[k])) for j in range(0, min(k, 6))]
    worst = max(d for j, d in lhs if d is not None)
    note = " (j=6 is the first term of G(7))" if k == 7 else ""
    ok = worst <= G[k]; bad += not ok
    print("(GD) at k=%d, room %d: largest Delta over j<k%s: %d, against G(k) %s %d -> %s" %
          (k, GAMMA[k], " except 6" if k == 7 else "", worst, ">=" if k >= 7 else "=", G[k], "ok" if ok else "FAIL"))
# rooms not settled by the floors
for h in range(2, 9):
    print("(CV) open at height %d for S = %d..%d" % (h, GAMMA[h], THRESH[h] - 2) if GAMMA[h] <= THRESH[h] - 2 else "(CV) settled at height %d" % h,
          "(searched)" if h <= 5 else "")
for i in range(0, 8):
    cases = [(j, S) for j in range(i + 1, 9) for S in range(GAMMA[j], THRESH[i])]
    if cases:
        print("(CM) open for i=%d (heights i' up to 8): %s" % (i, ", ".join("i'=%d S=%d" % c for c in cases)))
print("all checks hold" if not bad else "SOME CHECK FAILS")
