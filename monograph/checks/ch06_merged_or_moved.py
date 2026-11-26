"""Chapter six: what a part of the machine lost is at most what the run merged
plus what the rest now holds.  Every Turing machine with two states and two
symbols, on a short tape.

A configuration is (control, head, tape of L squares); symbol 0 is blank; a
head that leaves the tape halts the machine.  The starts a run could have had:
every filling of the first m squares, the other squares blank, control 0,
head 0.  After T steps, counted in halvings over the configurations still
possible:
  lost    what the first m squares could hold at the start, less what they
          could hold now
  merged  the starts, less the configurations still possible
  moved   what the other squares could hold now, and what control and head
          could hold now (both started known)
Checked on every machine: lost <= merged + moved, and the squares that
started blank hold no more halvings than the number of them that vary.  Also
counted: machines that clear the first m squares by merging alone, and
machines that clear them with no merge at all.
"""
import itertools
from math import log2

fails = []

def runs(q, L, m, T):
    H = q   # halted
    entries = [(w, mv, nx) for w in (0, 1) for mv in (-1, 1) for nx in range(q + 1)]
    keys = [(s, a) for s in range(q) for a in (0, 1)]
    for table in itertools.product(entries, repeat=len(keys)):
        d = dict(zip(keys, table))
        def step(c):
            s, h, tape = c
            if s == H: return c
            w, mv, nx = d[(s, tape[h])]
            t = tape[:h] + (w,) + tape[h + 1:]
            h2 = h + mv
            if h2 < 0 or h2 >= L: return (H, h, t)
            return (nx, h2, t)
        A0 = [(0, 0, inp + (0,) * (L - m)) for inp in itertools.product((0, 1), repeat=m)]
        A = set(A0)
        for _ in range(T): A = {step(c) for c in A}
        yield A0, A

def analyse(q, L, m, T):
    n = tight = by_merging = no_merge = 0
    for A0, A in runs(q, L, m, T):
        n += 1
        merged = log2(len(A0) / len(A))
        part = {c[2][:m] for c in A}; blank = {c[2][m:] for c in A}; ctl = {(c[0], c[1]) for c in A}
        lost = m - log2(len(part)); moved = log2(len(blank)) + log2(len(ctl))
        if lost > merged + moved + 1e-9: fails.append(('lost more than merged plus moved', q, L, m))
        varying = sum(1 for j in range(L - m) if len({t[j] for t in blank}) > 1)
        if log2(len(blank)) > varying + 1e-9: fails.append(('blank squares hold more than they vary', q, L, m))
        if len(A) > len(part) * len(blank) * len(ctl): fails.append(('pairs outside the grid', q, L, m))
        if lost == m:
            if abs(merged - m) < 1e-9 and moved == 0: by_merging += 1
            if merged == 0: no_merge += 1
        if lost > 0 and abs(lost - (merged + moved)) < 1e-9: tight += 1
    print('%d states, tape %d, %d unknown squares, %d steps: %d machines; met exactly on %d; '
          'cleared by merging alone on %d; cleared with no merge on %d' % (q, L, m, T, n, tight, by_merging, no_merge))
    if n != 20736: fails.append(('machine count', n))
    if by_merging == 0: fails.append(('no machine clears by merging alone', q, L, m))

analyse(2, 5, 2, 20)
analyse(2, 6, 3, 24)

# the bill split down the middle: two unknown bits, one blank square
A0 = [((x1, x2), 0) for x1 in (0, 1) for x2 in (0, 1)]
A = {((0, 0), x2 ^ z) for ((x1, x2), z) in A0}
lost = 2 - log2(len({p for p, _ in A})); merged = log2(len(A0) / len(A)); moved = log2(len({z for _, z in A}))
if (lost, merged, moved) != (2.0, 1.0, 1.0): fails.append(('split bill', lost, merged, moved))

print('failures:', len(fails), fails[:5])
