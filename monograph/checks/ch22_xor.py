"""Checks of what chapter twenty-two's penny game leaves out: a register that
holds two answers mixed.

The game puts a whole answer in a register of its own.  A machine that takes a
step by adding the step's answer into a register can add it into a register
that already holds a different answer, and then the register holds the two
mixed (their bitwise sum).  Checked in order:

1.  The play itself, on real registers.  With SHA-256 for the step, two
    256-bit registers and one erasure reach the fifth link of the chain, where
    the game's wall for two pennies and one mark is the fourth.  Every move but
    the erasure is "add the hash of one register into the other", which undoes
    itself; the one erasure sets a register to zero.

2.  The bigger game, every play of it.  A board is the set of mixes the
    registers hold, taken as a subspace: registers may be added into one
    another, a query at step k may add answer k into any register but the one
    holding answer k-1 (which must be there whole, or be the input), and a mark
    throws away one register's worth (any hyperplane of the board).  Searched
    from the empty board for two registers with up to six marks and three
    registers with up to three:
      no marks       the wall is the game's, 3 and 7;
      M marks, M>=1  the wall is the game's wall for M + 1 marks.

3.  The same search with mixing switched off is the penny game, and gives the
    game's own wall, one less than 2 to the S, plus M times 2 to the (S - 2).
    That shows the search can tell the two apart.

Four registers are out of reach of this file's search in the time the tests
allow.  The same search written in C++ gave 15 with no marks and 23 with one,
which fits the pattern; this file doesn't check that.
"""
import hashlib

fails = []

# 1. the play, on real registers
def h(x: bytes) -> bytes:
    return hashlib.sha256(x).digest()
def xor(a: bytes, b: bytes) -> bytes:
    return bytes(p ^ q for p, q in zip(a, b))
x0 = b'the input, always there'.ljust(32, b'.')
chain = [x0]
for _ in range(6):
    chain.append(h(chain[-1]))
zero = bytes(32)
reg = [zero, zero]
erasures = 0
def query(source, target):
    """Add the hash of a register (or of the input) into the other register."""
    x = x0 if source is None else reg[source]
    assert source != target
    reg[target] = xor(reg[target], h(x))
query(None, 0)                 # 1 on                      (h1, 0)
query(0, 1)                    # 2 on                      (h1, h2)
query(None, 0)                 # 1 off, beside the input   (0, h2)
query(1, 0)                    # 3 on                      (h3, h2)
at_the_games_wall = reg == [chain[3], chain[2]]
query(0, 1)                    # 4 added into the register that holds 2
mixed = reg[1] == xor(chain[2], chain[4]) and reg[1] not in chain
reg[0] = zero; erasures += 1   # throw away 3: the one mark
query(None, 0)                 # 1 on again
query(0, 1)                    # 2 added into the mix, where it cancels: 4 alone
query(None, 0)                 # 1 off
alone = reg == [zero, chain[4]]
query(1, 0)                    # 5 on
if not (at_the_games_wall and mixed and alone and reg[0] == chain[5] and erasures == 1):
    fails.append(('1: the play', at_the_games_wall, mixed, alone, reg[0] == chain[5], erasures))
# every query undoes itself: doing it twice leaves the registers where they were
before = list(reg); query(1, 0); query(1, 0)
if reg != before:
    fails.append('1: a query is not its own undoing')

# 2 and 3. every play of the bigger game, and of the penny game inside it
def top(v):
    return v.bit_length() - 1
def reduce(basis, v):
    for b in basis:
        if v >> top(b) & 1:
            v ^= b
    return v
def add(basis, v):
    v = reduce(basis, v)
    if not v:
        return basis
    p = top(v)
    out = [b ^ v if b >> p & 1 else b for b in basis]
    out.append(v)
    out.sort(reverse=True)
    return tuple(out)
def hyperplane(basis, f):
    """The hyperplane of the board cut out by f, and a vector of the board outside it."""
    p = (f & -f).bit_length() - 1
    w = ()
    for i, b in enumerate(basis):
        if i != p:
            w = add(w, b ^ basis[p] if f >> i & 1 else b)
    return w, basis[p]
def walls(S, n, marks, mixing):
    """The farthest answer held whole with 0, 1, ..., marks marks."""
    seen = {()}
    level = [()]
    far = 0
    out = []
    for m in range(marks + 1):
        queue = list(level)
        i = 0
        while i < len(queue):
            V = queue[i]; i += 1
            d = len(V)
            for k in range(1, n + 1):
                ek = 1 << (k - 1)
                if not reduce(V, ek):
                    far = max(far, k)
                c = 0
                if k > 1:
                    prev = 1 << (k - 2)
                    if reduce(V, prev):
                        continue
                    for j, b in enumerate(V):
                        if prev >> top(b) & 1:
                            c |= 1 << j
                nxt = []
                if d <= S - 1:
                    for a in range(1 << d):
                        u = 0
                        for j in range(d):
                            if a >> j & 1:
                                u ^= V[j]
                        nxt.append(add(V, u ^ ek))
                for f in range(1, 1 << d):
                    if k > 1 and bin(f & c).count('1') & 1:
                        continue
                    w, u = hyperplane(V, f)
                    nxt.append(add(w, u ^ ek))
                for W in nxt:
                    if len(W) > S or W in seen:
                        continue
                    if not mixing and any(b & (b - 1) for b in W):
                        continue        # the penny game: every register holds one answer or none
                    seen.add(W); queue.append(W)
        out.append(far)
        level = []
        for V in queue:
            for f in range(1, 1 << len(V)):
                w, _ = hyperplane(V, f)
                if w in seen or (not mixing and any(b & (b - 1) for b in w)):
                    continue
                seen.add(w); level.append(w)
    return out
def game_wall(S, M):
    return 2 ** S - 1 + M * 2 ** (S - 2)
tried = 0
for S, marks in ((2, 6), (3, 3)):
    n = game_wall(S, marks + 2) + 1
    mixed_walls = walls(S, n, marks, mixing=True)
    penny_walls = walls(S, n, marks, mixing=False)
    tried += 2 * (marks + 1)
    if penny_walls != [game_wall(S, M) for M in range(marks + 1)]:
        fails.append(('3: the penny game', S, penny_walls))
    want = [game_wall(S, 0)] + [game_wall(S, M + 1) for M in range(1, marks + 1)]
    if mixed_walls != want:
        fails.append(('2: the game with mixing', S, mixed_walls, want))
if walls(2, 8, 1, mixing=True)[1] != 5 or walls(2, 8, 1, mixing=False)[1] != 4:
    fails.append('2: two registers and one mark')
print('walls searched:', tried)
print('failures:', len(fails))
for f in fails[:10]:
    print(f)
