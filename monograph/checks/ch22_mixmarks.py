"""Checks of the wall the chapter proves for a mixing machine with marks.

ch22_mixwall.py is about a machine that mixes answers in its registers and
throws nothing away: it gets no further than pennies.  With marks the chapter
proves a ceiling: with M marks no answer is held whole past
(M + 1) * 2^S - 1.

The argument.  Before the first mark nothing in any register is past 2^S.
From the first mark on, strike every answer up to 2^S out of every register.
What is left is a play of the same machine, started from blank registers,
with one mark fewer, on a strip that begins at 2^S + 1.

Checked here, on every board the machine reaches, for two registers with up
to five marks and three registers with up to two.  The machine searched is
the bigger one of ch22_mixwall_boards.py, which may also add one register
into another, so that everything found holds for the chapter's machine too.

1.  The step the argument takes: every board reached with M marks, with its
    answers up to 2^S struck out and the rest slid down by 2^S, is a board
    reached with M - 1 marks.

2.  The farthest answer held whole is under the ceiling.  It is also exactly
    the penny game's wall for one more mark, 2^S - 1 + (M + 1) * 2^(S-2).
    That this is the wall for every S and M the chapter proves another way,
    and ch22_mixexact.py checks that proof.
"""
import sys

fails = []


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
                out.append(W)
    return out


def marks(V):
    m, out = len(V), set()
    for c in range(1, 1 << m):
        i0 = (c & -c).bit_length() - 1
        out.add(canon([V[i] ^ V[i0] if (c >> i) & 1 else V[i] for i in range(m) if i != i0]))
    return out


def reached(S, n, M):
    """levels[m]: the boards reached with at most m marks."""
    levels, start = [], {()}
    for _ in range(M + 1):
        seen, frontier = set(start), list(start)
        while frontier:
            nxt = []
            for V in frontier:
                for W in queries(V, S, n):
                    if W not in seen:
                        seen.add(W)
                        nxt.append(W)
            frontier = nxt
        levels.append(seen)
        start = set(seen)
        for V in seen:
            start |= marks(V)
    return levels


boards = slid_down = 0
for S, n, M in ((2, 13, 5), (3, 14, 2)):
    u, cut = 2 ** (S - 2), 2 ** S
    levels = reached(S, n, M)
    for m, level in enumerate(levels):
        boards += len(level)
        far = max(k for V in level for k in range(1, n + 1) if member(V, 1 << (k - 1)))
        ceiling = (m + 1) * 2 ** S - 1
        if far > ceiling:
            fails.append('S=%d M=%d: whole answer %d is past the ceiling' % (S, m, far))
        if far != (2 ** S - 1 + (m + 1) * u if m else 2 ** S - 1):
            fails.append('S=%d M=%d: farthest whole answer %d' % (S, m, far))
        if m >= 1:
            for V in level:
                if all(b.bit_length() <= n - 1 for b in V):       # the search stops at answer n
                    slid_down += 1
                    if canon([b >> cut for b in V]) not in levels[m - 1]:
                        fails.append('S=%d M=%d: %s slid down is not a board of %d marks' % (S, m, V, m - 1))
        print('S=%d, %d marks: %d boards; farthest whole answer %d; proved ceiling %d' % (S, m, len(level), far, ceiling))

print('boards reached: %d; boards slid down and found again: %d' % (boards, slid_down))
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
