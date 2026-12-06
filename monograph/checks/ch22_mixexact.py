"""Checks of the exact wall of the mixing machine with marks.

ch22_mixmarks.py checks a ceiling that is easy to prove and too high.  The
wall itself is the penny game's wall for one more mark: with S registers and
M marks, M at least 1, no answer is held whole past

        2^S - 1 + (M + 1) * 2^(S-2).

The proof reads a board the way the walk reads pennies, on what the registers
span.  A board is a set of vectors closed under adding.  Take its farthest
square.  If what lies behind it, with one register fewer, reaches the square
beside it, the square is loose: clear it out of every vector.  If not it is
pinned, and the vector that has it is kept, with its free squares cleared.
What is kept is the board's frozen part.  The frozen part has a number of
spare registers f, its whole answers are its pure squares, the free squares
are 1 to 2^f and the 2^f squares after each pure square, and the reach is the
highest pure square plus 2^f - 1, or 2^f - 1 with none.

A board is anchored if its frozen part has a whole answer on top and what is
under it would wash out with all S registers to play with.

Checked here.

1.  The walk's lemmas, on every board in a small strip and on boards drawn
    at random with up to six registers:
      the frozen part is the board with its free squares cleared;
      one more register and one more vector never take a free square away;
      a vector made of free squares changes nothing, with one more register;
      one more register lifts the reach by 2^f at least;
      no whole answer is past the reach, and the square after a whole
      answer is free.
2.  A step of the machine never changes the frozen part, and two boards in a
    small strip can be turned into each other without a mark exactly when
    their frozen parts are the same.  A board and its frozen part have the
    same frozen part with one more register.
3.  The three lemmas about a mark.  A board that washes out has no gap: its
    lowest square past halfway is within 3 * 2^(S-2).  If a mark leaves an
    anchored board whose anchor c is past 5 * 2^(S-2) and past everything
    frozen before the mark, the board before was anchored too; and if it was
    one whole answer alone, on a, then c is at most a + 2^(S-2).
4.  On every board the machine reaches, for two registers with up to five
    marks and three with up to three: the reach is inside the wall, an
    anchor after m marks is no further than (m + 3) * 2^(S-2), no square is
    more than one past the wall, nothing frozen is more than one past the
    wall before, and the farthest whole answer is the wall exactly.
"""
import random
import sys

fails = []


def note(text):
    if len(fails) < 40:
        fails.append(text)
    else:
        fails.append('')


# ---------------------------------------------------------------- boards

def canon(vectors):
    """The reduced basis, largest first; square k is bit k - 1."""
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


def squares(V):
    s = 0
    for b in V:
        s |= b
    return s


def top(V):
    return squares(V).bit_length()


def clear(V, mask):
    return canon([b & ~mask for b in V])


def marks(V):
    m, out = len(V), set()
    for c in range(1, 1 << m):
        i0 = (c & -c).bit_length() - 1
        out.add(canon([V[i] ^ V[i0] if (c >> i) & 1 else V[i] for i in range(m) if i != i0]))
    return out


def queries(V, S, n):
    """Every board one step of the machine away, with no answer past n."""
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


# ---------------------------------------------------------------- the walk

def read(P, p):
    """Spare registers, pure squares, free squares (a mask) and reach of a frozen part."""
    f = p - len(P)
    pure = [b.bit_length() for b in P if b & (b - 1) == 0]
    run = (1 << (1 << f)) - 1
    free = run
    for j in pure:
        free |= run << j
    return f, pure, free, max(pure + [0]) + (1 << f) - 1


memo = {}


def frozen(X, p):
    """The frozen part of the board X with p registers in hand."""
    if not X:
        return ()
    key = (X, p)
    if key in memo:
        return memo[key]
    w, behind = X[0], X[1:]
    a = w.bit_length()
    P1 = frozen(behind, p - 1)
    _, _, free1, reach1 = read(P1, p - 1)
    if reach1 >= a - 1:
        out = frozen(canon(behind + (w ^ (1 << (a - 1)),)), p)
    else:
        out = canon(P1 + (w & ~free1,))
    memo[key] = out
    return out


def walk(X, p):
    P = frozen(X, p)
    return (P,) + read(P, p)


def blank(X, S):
    return not frozen(X, S)


def anchor(P, S):
    """The anchor of a frozen part, or 0 if the board is not anchored."""
    if not P or P[0] & (P[0] - 1):
        return 0
    return P[0].bit_length() if blank(P[1:], S) else 0


# ---------------------------------------------------------------- 1. the walk's lemmas

def check_walk_lemmas(U, S, zs, tag):
    d = len(U)
    for p in range(d, S + 1):
        P, f, pure, free, reach = walk(U, p)
        if clear(U, free) != P:
            note('%s %s p=%d: frozen part is not the board with free squares cleared' % (tag, U, p))
        if squares(U) & ~(squares(P) | free):
            note('%s %s p=%d: a square neither frozen nor free' % (tag, U, p))
        for b in U:
            if b & (b - 1) == 0:
                k = b.bit_length()
                if k > reach or not (free >> k) & 1:
                    note('%s %s p=%d: whole answer %d past the reach or before a square not free' % (tag, U, p, k))
        if p == S:
            continue
        P2, f2, _, free2, reach2 = walk(U, p + 1)
        if reach2 < reach + (1 << f):
            note('%s %s p=%d: one more register lifts the reach by less than 2^f' % (tag, U, p))
        if frozen(P, p + 1) != P2:
            note('%s %s p=%d: the frozen part reads differently with one more register' % (tag, U, p))
        for z in zs:
            Z = canon(U + (z,))
            if len(Z) > p + 1:
                continue
            PZ, _, _, freeZ, reachZ = walk(Z, p + 1)
            if free & ~freeZ:
                note('%s %s + %d p=%d: a free square was lost' % (tag, U, z, p))
            if z & ~free == 0 and PZ != P2:
                note('%s %s + %d p=%d: a vector of free squares changed the frozen part' % (tag, U, z, p))


def every_board(S, n):
    seen, frontier = {()}, [()]
    while frontier:
        nxt = []
        for V in frontier:
            if len(V) == S:
                continue
            for v in range(1, 1 << n):
                W = canon(V + (v,))
                if W not in seen:
                    seen.add(W)
                    nxt.append(W)
        frontier = nxt
    return seen


def random_board(rng, S, n, dims):
    u = 1 << (S - 2)
    spots = [lambda: rng.randint(1, n), lambda: rng.randint(1, 2 * u), lambda: rng.randint(2 * u, 4 * u),
             lambda: rng.randint(4 * u, 8 * u), lambda: rng.randint(1, 4 * u)]
    V = []
    for _ in range(dims):
        v = 0
        for _ in range(rng.randint(1, 3)):
            v ^= 1 << (min(n, rng.choice(spots)()) - 1)
        V.append(v)
    return canon(V)


small = boards_small = 0
for S, n in ((2, 9), (3, 7), (4, 6)):
    everything = sorted(every_board(S, n))
    zs = list(range(1, 1 << n))
    for U in everything:
        check_walk_lemmas(U, S, zs, 'S=%d' % S)
    boards_small += len(everything)
    print('S=%d: the walk\'s lemmas on all %d boards with no answer past %d' % (S, len(everything), n))

rng = random.Random(22)
drawn = 0
for S, n, count in ((3, 20, 1500), (4, 36, 1500), (5, 72, 1000), (6, 140, 600)):
    for _ in range(count):
        U = random_board(rng, S, n, rng.randint(1, S))
        zs = [rng.getrandbits(n) or 1 for _ in range(6)]
        _, _, _, free, _ = walk(U, len(U))
        zs += [z & free for z in zs] + [1 << (rng.randint(1, n) - 1) for _ in range(4)]
        check_walk_lemmas(U, S, [z for z in zs if z], 'S=%d' % S)
        drawn += 1
    memo.clear()
print('the walk\'s lemmas on %d boards drawn at random, three to six registers' % drawn)

# ---------------------------------------------------------------- 2. a step changes nothing

classes = 0
for S, n in ((2, 7), (3, 6)):
    everything = sorted(every_board(S, n))
    index = {V: i for i, V in enumerate(everything)}
    parent = list(range(len(everything)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for V in everything:
        for W in queries(V, S, n):
            if frozen(V, S) != frozen(W, S):
                note('S=%d: a step from %s to %s changed the frozen part' % (S, V, W))
            a, b = find(index[V]), find(index[W])
            if a != b:
                parent[a] = b
    by_class, by_frozen = {}, {}
    for V in everything:
        by_class.setdefault(find(index[V]), set()).add(frozen(V, S))
        by_frozen.setdefault(frozen(V, S), set()).add(find(index[V]))
    if any(len(x) != 1 for x in by_class.values()) or any(len(x) != 1 for x in by_frozen.values()):
        note('S=%d: boards joined without a mark and boards with one frozen part are not the same sets' % S)
    for P in by_frozen:
        if frozen(P, S) != P or find(index[P]) not in by_frozen[P]:
            note('S=%d: the frozen part %s is not a board of its own class' % (S, P))
    classes += len(by_frozen)
    print('S=%d, no answer past %d: %d boards fall into %d classes, one frozen part each' % (S, n, len(everything), len(by_frozen)))

# ---------------------------------------------------------------- 3. the lemmas about a mark

def check_mark(V, H, S, tally):
    u = 1 << (S - 2)
    PK = frozen(H, S)
    c = anchor(PK, S)
    if c <= 5 * u:
        return
    PV = frozen(V, S)
    if c <= top(PV):
        return
    tally[0] += 1
    a = anchor(PV, S)
    if not a:
        note('S=%d: mark from %s to %s: anchored after, at %d, and not before' % (S, V, H, c))
    elif len(PV) == 1:
        tally[1] += 1
        if c > a + u:
            note('S=%d: mark from %s to %s: lone answer on %d, anchor after on %d' % (S, V, H, a, c))


def check_gap(X, S, tally):
    u = 1 << (S - 2)
    if X and blank(X, S):
        tally[2] += 1
        high = squares(X) >> (2 * u)
        if squares(X).bit_length() > 4 * u or (high and (high & -high).bit_length() > u):
            note('S=%d: the blank board %s has a gap' % (S, X))


tally = [0, 0, 0]
rng = random.Random(1961)
for S, n, count in ((3, 24, 40000), (4, 44, 40000), (5, 90, 25000), (6, 180, 10000)):
    u = 1 << (S - 2)
    for _ in range(count):
        # an anchored board, and one more vector
        c = rng.randint(5 * u + 1, min(n - 1, 9 * u))
        H = []
        for _ in range(rng.randint(0, S - 2)):
            v = 0
            for _ in range(rng.randint(1, 3)):
                v ^= 1 << (rng.choice([rng.randint(1, 2 * u), rng.randint(1, 4 * u), rng.randint(u, 3 * u), rng.randint(1, u + 1)]) - 1)
            H.append(v)
        t = 1 << (c - 1)
        for _ in range(rng.randint(0, 2)):
            t ^= 1 << (rng.randint(1, 4 * u) - 1)
        H.append(t)
        if rng.random() < 0.5:
            H.append(1 << (rng.randint(c + 1, min(n, c + 2 * u)) - 1))
        H = canon(H)
        if len(H) > S - 1:
            continue
        z = 0
        for _ in range(rng.randint(1, 3)):
            z ^= 1 << (max(1, rng.choice([rng.randint(1, 2 * u), rng.randint(c - 2 * u, c - 1), rng.randint(c - u, c - 1),
                                           rng.randint(1, n), rng.randint(2 * u + 1, c - 1), rng.randint(c + 1, min(n, c + 2 * u))])) - 1)
        V = canon(H + (z,))
        if len(V) != len(H) + 1:
            continue
        for K in marks(V):
            check_mark(V, K, S, tally)
    for _ in range(count // 3):
        check_gap(random_board(rng, S, 4 * u, rng.randint(1, S)), S, tally)
    memo.clear()
for S, n in ((2, 7), (3, 6), (4, 5)):
    for X in every_board(S, n):
        check_gap(X, S, tally)
print('marks that leave a far anchor past everything frozen: %d, of them from one whole answer alone: %d; boards that wash out: %d'
      % tuple(tally))

# ---------------------------------------------------------------- 4. every board the machine reaches

def reached(S, n, M):
    """least[V]: the fewest marks with which the board V is reached."""
    least, start = {}, {()}
    for m in range(M + 1):
        frontier = [V for V in start if V not in least]
        for V in frontier:
            least[V] = m
        while frontier:
            nxt = []
            for V in frontier:
                for W in queries(V, S, n):
                    if W not in least:
                        least[W] = m
                        nxt.append(W)
            frontier = nxt
        start = set()
        for V, mv in least.items():
            if mv == m:
                start |= marks(V)
    return least


boards = 0
for S, n, M in ((2, 13, 5), (3, 16, 3)):
    u = 1 << (S - 2)
    wall = [4 * u - 1] + [(m + 5) * u - 1 for m in range(1, M + 1)]
    least = reached(S, n, M)
    boards += len(least)
    far, anchors = [0] * (M + 1), [0] * (M + 1)
    for V, m in least.items():
        P, f, pure, free, reach = walk(V, S)
        if reach > wall[m]:
            note('S=%d: %s reached with %d marks has reach %d' % (S, V, m, reach))
        if top(V) > wall[m] + 1:
            note('S=%d: %s reached with %d marks has a square more than one past the wall' % (S, V, m))
        if (m == 0 and P) or (m >= 1 and top(P) > wall[m - 1] + 1):
            note('S=%d: %s reached with %d marks has too far a frozen part %s' % (S, V, m, P))
        c = anchor(P, S)
        if c:
            anchors[m] = max(anchors[m], c)
            if c > (m + 3) * u:
                note('S=%d: %s reached with %d marks is anchored at %d' % (S, V, m, c))
        for b in V:
            if b & (b - 1) == 0:
                far[m] = max(far[m], b.bit_length())
                if b.bit_length() > reach:
                    note('S=%d: %s holds a whole answer past its reach' % (S, V))
        if m >= 1 and P:
            # the mark lemmas on real plays: every mark out of this board
            for K in marks(V):
                check_mark(V, K, S, tally)
    for m in range(M + 1):
        best = max(far[:m + 1])
        if best != min(wall[m], n):
            note('S=%d M=%d: farthest whole answer %d, wall %d' % (S, m, best, wall[m]))
        print('S=%d, %d marks: farthest whole answer %d; wall %d; farthest anchor %d, allowed %d'
              % (S, m, best, wall[m], max(anchors[:m + 1]), (m + 3) * u if m else 0))
    memo.clear()

print('boards in small strips: %d; classes: %d; boards reached by the machine: %d' % (boards_small, classes, boards))
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
