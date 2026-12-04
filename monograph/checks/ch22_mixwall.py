"""Checks of the wall for a machine that mixes and never erases.

Chapter twenty-two's penny game puts one whole answer in a register.  A real
machine can add an answer into a register that already holds one, and then the
register holds the two mixed.  The chapter says that until something is
erased this buys nothing: every board the mixing machine reaches has, under
it, a board the pennies reach with the same number of registers, and every
whole answer on the mixing machine's board is a penny on that one.  So the
wall, one less than 2 to the S, stands for the mixing machine too.

The argument sorts the mixing machine's moves into four kinds.  Take answer k
and the board before the move.
    place    answer k was nowhere; now a register holds it whole
    remove   answer k was whole in a register; now it is nowhere
    join     answer k was nowhere; now it is mixed into registers that hold
             other things
    leave    answer k was mixed in with other things; now it is nowhere
Every move of the machine is one of these or two of them in a row.  The
argument shows that any play can be played again with no leave in it and end
on the same board, and a play with no leave in it is a penny play with joins
laid over it.  Take the joins out and what is left is a legal penny play that
ends on pennies sitting under the board.

Checked here, in order:

1.  The two games written out as rules and searched to the end, for two and
    three registers: the full mixing game (a query at step k may put answer k
    anywhere, into any mix, so long as the answer before it is whole
    somewhere and stays whole), and the same game with every leave forbidden.
    They reach the same boards, every one.

2.  On every one of those boards there is a set of answers, one to a
    register, that the penny game reaches with the same number of registers
    and that every register of the board can be read off against.  Every
    whole answer on the board is in that set, so none is past the wall.

3.  The argument's own recipe, run.  A random play of the mixing machine with
    leaves in it is rewritten by the recipe, one leave at a time, into a play
    with none.  A referee that knows only the rule of the full game checks
    every move of the rewritten play and checks it ends on the same board.
    Then the joins are struck out and a second referee that knows only the
    penny game checks what is left.  Done for two to six registers.

A search that stops at answer n is a search of the whole game up to n: strike
every answer past n out of any play and what is left is still a legal play.
So part 1 with n = 2^S is every play there is, as far as the wall goes.

Four registers are out of reach of parts 1 and 2 in the time the tests allow.
Run with --four to do them here (about an hour), or run the same search
written in C++, ch22_mixwall_search.cpp, which takes seconds: 1683569 boards
with answers up to 16, the same boards with no leave, farthest whole answer 15,
and a penny board under every one.
This file doesn't check that.
"""
import random
import sys

fails = []


# ---------------------------------------------------------------- boards
# A board is the set of everything the registers can be added up to make:
# a subspace, kept as its reduced basis.  Answer k is bit k-1.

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


def legal(V, W, k, S):
    """The rule of the full game, and nothing else: a query at step k."""
    e = 1 << (k - 1)
    if len(V) > S or len(W) > S:
        return False
    if k > 1 and not (member(V, e >> 1) and member(W, e >> 1)):
        return False
    return canon(V + (e,)) == canon(W + (e,))


def queries(V, S, n):
    """Every board one query away from V."""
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


def reach(S, n, leaves_allowed):
    seen = {()}
    frontier = [()]
    while frontier:
        nxt = []
        for V in frontier:
            for k, W in queries(V, S, n):
                if not leaves_allowed:
                    before, after = status(V, k), status(W, k)
                    if before == 'mixed' or (before == 'whole' and after != 'nowhere'):
                        continue
                if W not in seen:
                    seen.add(W)
                    nxt.append(W)
        frontier = nxt
    return seen


def penny_boards(S, n):
    seen = {frozenset()}
    frontier = [frozenset()]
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
    return seen


def sits_under(B, V):
    """One answer of B to a register: the board read against B loses nothing."""
    mask = sum(1 << (k - 1) for k in B)
    return len(B) == len(V) and len(canon([b & mask for b in V])) == len(V)


boards_searched = 0
for S in (2, 3, 4) if '--four' in sys.argv else (2, 3):
    n = 2 ** S
    full = reach(S, n, True)
    plain = reach(S, n, False)
    pennies = penny_boards(S, n)
    boards_searched += len(full)
    if full != plain:
        fails.append('S=%d: %d boards with leaves, %d without' % (S, len(full), len(plain)))
    farthest = 0
    for V in full:
        wholes = [k for k in range(1, n + 1) if status(V, k) == 'whole']
        farthest = max([farthest] + wholes)
        under = [B for B in pennies if sits_under(B, V)]
        if not under:
            fails.append('S=%d: no penny board under %s' % (S, V))
        elif not all(set(wholes) <= B for B in under):
            fails.append('S=%d: a whole answer off the pennies under %s' % (S, V))
    if farthest != 2 ** S - 1:
        fails.append('S=%d: farthest whole answer %d' % (S, farthest))
    whole_boards = {frozenset(k for k in range(1, n + 1) if status(V, k) == 'whole')
                    for V in full if all(b & (b - 1) == 0 for b in V)}
    if whole_boards != pennies:
        fails.append('S=%d: the all-whole boards are not the penny boards' % S)
    print('S=%d, answers up to %d: %d boards, the same %d with no leave; farthest whole answer %d; '
          'a penny board under every one' % (S, n, len(full), len(plain), farthest))


# ------------------------------------------------------- the recipe, run
# A play is a list of moves: ('place', k), ('remove', k), ('join', k, A) where
# A is the set of pennies whose registers answer k is added into, ('leave', k).
# The table keeps one register per penny.

class Table:
    def __init__(self, S):
        self.S = S
        self.reg = {}
        self.joined = {}
        self.clock = 0

    def board(self):
        return canon(list(self.reg.values()))

    def whole(self, p):
        return p in self.reg and self.reg[p] == 1 << (p - 1)

    def gate(self, k):
        return k == 1 or self.whole(k - 1)

    def ghost(self, k):
        return k not in self.reg and any(v >> (k - 1) & 1 for v in self.reg.values())

    def support(self, c):
        return frozenset(p for p, v in self.reg.items() if v >> (c - 1) & 1 and p != c)

    def do(self, move):
        self.clock += 1
        kind, k = move[0], move[1]
        e = 1 << (k - 1)
        assert self.gate(k), move
        if kind == 'place':
            assert k not in self.reg and not self.ghost(k) and len(self.reg) < self.S, move
            self.reg[k] = e
        elif kind == 'remove':
            assert self.whole(k), move
            del self.reg[k]
        elif kind == 'join':
            A = move[2]
            assert A and k not in self.reg and not self.ghost(k), move
            assert all(p in self.reg for p in A) and (k - 1) not in A, move
            for p in A:
                self.reg[p] |= e
            self.joined[k] = self.clock
        elif kind == 'leave':
            if self.ghost(k):
                for p in self.reg:
                    self.reg[p] &= ~e
                del self.joined[k]
            else:
                assert k in self.reg and not self.whole(k), move
                rest = self.reg.pop(k) ^ e
                heir = min((c for c in self.joined if rest >> (c - 1) & 1), key=self.joined.get)
                for p in self.reg:
                    if self.reg[p] >> (heir - 1) & 1:
                        self.reg[p] ^= rest
                self.reg[heir] = rest
                del self.joined[heir]
        else:
            raise AssertionError(move)


def options(t, n):
    out = []
    for k in range(1, n + 1):
        if not t.gate(k):
            continue
        if k in t.reg:
            out.append(('remove', k) if t.whole(k) else ('leave', k))
        elif t.ghost(k):
            out.append(('leave', k))
        else:
            if len(t.reg) < t.S:
                out.append(('place', k))
            others = [p for p in t.reg if p != k - 1]
            if others:
                A = frozenset(p for p in others if random.random() < 0.5) or frozenset([random.choice(others)])
                out.append(('join', k, A))
    return out


def random_play(S, n, length, most_leaves):
    """A play that climbs, mixes on the way, and takes mixed pennies off when it can."""
    t, play, leaves = Table(S), [], 0
    for _ in range(length):
        opts = options(t, n)
        if leaves >= most_leaves:
            opts = [m for m in opts if m[0] != 'leave']
        if not opts:
            break
        weights = []
        for m in opts:
            if m[0] == 'leave':
                weights.append(40 if m[1] in t.reg else 1)
            elif m[0] == 'join':
                weights.append(2 * m[1])
            else:
                weights.append(m[1] * m[1])
        move = random.choices(opts, weights)[0]
        leaves += move[0] == 'leave'
        t.do(move)
        play.append(move)
    return play


def one_leave_fewer(play, S):
    """The recipe: the play up to and through its first leave, played again with no leave."""
    i = next(j for j, m in enumerate(play) if m[0] == 'leave')
    k = play[i][1]
    t, joined_at = Table(S), {}
    for j, m in enumerate(play[:i]):
        t.do(m)
        if m[0] == 'join':
            joined_at[m[1]] = j
    if t.ghost(k):
        j = joined_at[k]
        return play[:j] + play[j + 1:i] + play[i + 1:]
    kinds['a penny that was mixed'] += 1
    ghosts = [c for c in joined_at if t.reg[k] >> (c - 1) & 1]
    heir = min(ghosts, key=joined_at.get)
    j = joined_at[heir]
    A1 = play[j][2]
    tail = play[j + 1:i]
    pennies_only = [m for m in tail if m[0] != 'join']
    undo = [('remove' if m[0] == 'place' else 'place', m[1]) for m in reversed(pennies_only)]

    def moved(m):
        if m[0] == 'join' and k in m[2]:
            return ('join', m[1], frozenset(((m[2] - {k}) ^ (A1 - {k})) | {heir}))
        return m
    return (play[:j] + pennies_only + [('remove', k)] + undo + [('place', heir)]
            + [moved(m) for m in tail] + play[i + 1:])


def refereed(play, S):
    """Run a play with the full game's rule checked on every move.  Returns the last board."""
    t = Table(S)
    V = ()
    for m in play:
        t.do(m)
        W = t.board()
        assert legal(V, W, m[1], S), m
        V = W
    return V, set(t.reg)


def penny_referee(play, S):
    B = set()
    for kind, k in play:
        assert k == 1 or (k - 1) in B, (kind, k)
        if kind == 'place':
            assert k not in B and len(B) < S, (kind, k)
            B.add(k)
        else:
            assert k in B, (kind, k)
            B.remove(k)
    return B


random.seed(22)
kinds = {'a penny that was mixed': 0}
plays_rewritten = leaves_removed = longest = farthest_whole = 0
for S in (2, 3, 4, 5, 6):
    for trial in range(60):
        play = random_play(S, 3 * S + 4, 60 + 20 * S, 8)
        try:
            target, _ = refereed(play, S)
            new = play
            while any(m[0] == 'leave' for m in new):
                new = one_leave_fewer(new, S)
                leaves_removed += 1
            end, pennies = refereed(new, S)
            if end != target:
                fails.append('S=%d trial %d: the rewritten play ends on another board' % (S, trial))
            B = penny_referee([m for m in new if m[0] != 'join'], S)
            if B != pennies or not sits_under(B, end):
                fails.append('S=%d trial %d: the pennies left are not under the board' % (S, trial))
            if not all(k in B for k in range(1, 3 * S + 5) if status(end, k) == 'whole'):
                fails.append('S=%d trial %d: a whole answer with no penny' % (S, trial))
            plays_rewritten += 1
            farthest_whole = max([farthest_whole] + [k for k in B if status(end, k) == 'whole'])
            longest = max(longest, len(new))
        except AssertionError as err:
            fails.append('S=%d trial %d: illegal move %s' % (S, trial, err))

print('boards searched: %d' % boards_searched)
print('plays rewritten with no leave and refereed: %d (%d leaves taken out, %d of them of a penny that was '
      'mixed; longest rewritten play %d moves)' % (plays_rewritten, leaves_removed, kinds['a penny that was mixed'], longest))
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
