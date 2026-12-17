"""Checks of the countable claims in chapter twenty-two that leave the strip: the penny game on trees
and on tables, and the butterfly in rounded arithmetic.

A penny goes on a node only while every node it is worked out from holds a penny; it comes off for
nothing while they all do, and otherwise coming off is a mark. A node worked out from the input alone
(a leaf of a tree, the first corner of a table) can always go on and always comes off for nothing.
S pennies, M marks, every move one tick. The checks search the whole game on small trees and tables,
play out the plays the chapter describes, and count what a butterfly forgets when its sums are rounded."""
from collections import Counter
from math import log2
import random
fails = []

# ---------------- the game on any graph, by search ----------------
def ticks(needs, goal, S, mmax, alone=False, burn=False):
    """fewest ticks until the goal holds a penny (with alone: until it holds the only penny), for each
    budget of marks 0..mmax; None where no play does it. With burn every lift is free: marks to burn."""
    nodes = sorted(needs); bit = {v: 1 << j for j, v in enumerate(nodes)}
    pairs = [(bit[v], sum(bit[u] for u in needs[v])) for v in nodes]; g = bit[goal]
    best = [None] * (mmax + 1); seen = {0: 0}; layer = [(0, 0)]; d = 0
    while layer and best[0] is None:
        nxt = []
        for s, m in layer:
            if seen[s] != m or best[m] is not None: continue
            if (s == g) if alone else (s & g):
                for k in range(m, mmax + 1):
                    if best[k] is None: best[k] = d
                continue
            room = bin(s).count("1") < S
            for b, nd in pairs:
                ok = s & nd == nd
                if s & b: t, c = s ^ b, 0 if (ok or burn) else 1
                elif ok and room: t, c = s | b, 0
                else: continue
                c += m
                if c <= mmax and seen.get(t, mmax + 1) > c:
                    seen[t] = c; nxt.append((t, c))
        layer = nxt; d += 1
    return best

def needed(needs, goal):
    out = set(); todo = [goal]
    while todo:
        v = todo.pop()
        if v not in out: out.add(v); todo += needs[v]
    return out

def run(needs, script, S):
    """(board, marks) after the moves, or None if a move breaks the rules"""
    board = set(); marks = 0
    for sign, v in script:
        ok = all(u in board for u in needs[v])
        if sign == "+":
            if v in board or not ok or len(board) >= S: return None
            board.add(v)
        else:
            if v not in board: return None
            board.remove(v); marks += 0 if ok else 1
    return board, marks

def tree(h):
    """the complete tree of height h, the root numbered 1 and the children of v numbered 2v and 2v + 1"""
    n = 2 ** (h + 1)
    return {v: ([2 * v, 2 * v + 1] if 2 * v < n else []) for v in range(1, n)}
def triangle(h):
    """rows 0..h, row r has h + 1 - r cells, cell (r, i) worked out from (r - 1, i) and (r - 1, i + 1)"""
    return {(r, i): ([(r - 1, i), (r - 1, i + 1)] if r else []) for r in range(h + 1) for i in range(h + 1 - r)}
def square(n):
    """n by n cells, cell (i, j) worked out from the cell above and the cell on its left"""
    return {(i, j): ([(i - 1, j)] if i else []) + ([(i, j - 1)] if j else []) for i in range(n) for j in range(n)}

# ---------------- every graph: two ticks a node, and marks only ever replace room or time ----------------
rng = random.Random(22)
for trial in range(40):
    n = rng.randint(4, 8)
    needs = {v: sorted(rng.sample(range(v), rng.randint(0, min(2, v)))) for v in range(n)}
    goal = n - 1; N = len(needed(needs, goal))
    for S in range(1, N + 1):
        free = ticks(needs, goal, S, 4); burned = ticks(needs, goal, S, 0, burn=True)[0]
        many = ticks(needs, goal, S, 3 * n)[-1]
        if any(t is not None and t < 2 * N - S for t in free): fails.append(f"a graph beats two ticks a node: {needs}, S = {S}")
        if any(a is not None and (b is None or b > a) for a, b in zip(free, free[1:])): fails.append(f"a mark hurt: {needs}, S = {S}")
        if many != burned: fails.append(f"marks to burn is not the ordinary game: {needs}, S = {S}")
        if S > 1 and any(a is not None and (b is None or b > a) for a, b in zip(ticks(needs, goal, S - 1, 4), free)):
            fails.append(f"a penny hurt: {needs}, S = {S}")

# ---------------- trees, searched with boards taken up to swapping the two children of a node ----------------
class TreeGame:
    def __init__(self, h, S):
        self.h, self.S = h, S
        self.ids = [dict() for _ in range(h + 1)]; self.rec = [[] for _ in range(h + 1)]
        self.memo = [dict() for _ in range(h + 1)]
    def intern(self, k, on, l, r):
        if l > r: l, r = r, l
        key = (on, l, r); i = self.ids[k].get(key)
        if i is None:
            size = on + (self.rec[k - 1][l][3] + self.rec[k - 1][r][3] if k else 0)
            i = self.ids[k][key] = len(self.rec[k]); self.rec[k].append((on, l, r, size))
        return i
    def moves(self, k, i):
        out = self.memo[k].get(i)
        if out is not None: return out
        on, l, r, size = self.rec[k][i]; out = []
        kids = k == 0 or (self.rec[k - 1][l][0] and self.rec[k - 1][r][0])
        if on: out.append((self.intern(k, 0, l, r), 0 if kids else 1))
        elif kids and size < self.S: out.append((self.intern(k, 1, l, r), 0))
        if k:
            for t, c in self.moves(k - 1, l):
                if size - self.rec[k - 1][l][3] + self.rec[k - 1][t][3] <= self.S: out.append((self.intern(k, on, t, r), c))
            if l != r:
                for t, c in self.moves(k - 1, r):
                    if size - self.rec[k - 1][r][3] + self.rec[k - 1][t][3] <= self.S: out.append((self.intern(k, on, l, t), c))
        self.memo[k][i] = out
        return out
    def ticks(self, mmax, alone=False, burn=False):
        h = self.h; e = self.intern(0, 0, 0, 0)
        for k in range(1, h + 1): e = self.intern(k, 0, e, e)
        best = [None] * (mmax + 1); seen = {e: 0}; layer = [(e, 0)]; d = 0
        while layer and best[0] is None:
            nxt = []
            for s, m in layer:
                if seen[s] != m or best[m] is not None: continue
                on, _, _, size = self.rec[h][s]
                if on and (size == 1 or not alone):
                    for k in range(m, mmax + 1):
                        if best[k] is None: best[k] = d
                    continue
                for t, c in self.moves(h, s):
                    c = m if burn else c + m
                    if c <= mmax and seen.get(t, mmax + 1) > c:
                        seen[t] = c; nxt.append((t, c))
            layer = nxt; d += 1
        return best

def tree_ticks(h, S, mmax, **how): return TreeGame(h, S).ticks(mmax, **how)

# the tree search agrees with the plain search where both are small
for h, S, mmax in ((2, 4, 2), (3, 5, 2), (3, 6, 1)):
    if tree_ticks(h, S, mmax) != ticks(tree(h), 1, S, mmax): fails.append(f"the two searches disagree on the tree of height {h}")
    if tree_ticks(h, S, mmax, alone=True) != ticks(tree(h), 1, S, mmax, alone=True): fails.append(f"the two searches disagree, clean, height {h}")

# room. With marks to burn a tree of height h takes h + 2 pennies and no fewer.
for h in range(1, 6):
    if tree_ticks(h, h + 1, 0, burn=True)[0] is not None: fails.append(f"{h + 1} pennies do a tree of height {h}")
    if tree_ticks(h, h + 2, 0, burn=True)[0] is None: fails.append(f"{h + 2} pennies and marks to burn do not do a tree of height {h}")
# With no marks it takes h - 1 + ginv(h + 1): 3, 4, 5, 6, 8 for heights one to five (Kralovic; Chan and others).
def g(delta): return 0 if delta == 1 else 2 ** (g(delta - 1) + delta - 2) + g(delta - 1)
def ginv(x): return next(delta for delta in range(1, 6) if g(delta) >= x)
if [g(delta) for delta in (1, 2, 3, 4)] != [0, 1, 5, 133]: fails.append("the function g")
no_marks = {h: h - 1 + ginv(h + 1) for h in range(1, 7)}
if no_marks != {1: 3, 2: 4, 3: 5, 4: 6, 5: 8, 6: 9}: fails.append("the room a tree takes with no marks, by the formula")
if [h + ginv(h) for h in range(1, 7)] != [3, 5, 6, 7, 8, 10]: fails.append("the room a clean finish takes with no marks, by the formula")
for h in range(1, 6):
    if tree_ticks(h, no_marks[h] - 1, 0)[0] is not None: fails.append(f"a tree of height {h} with no marks in less room than the formula")
for h in range(1, 5):
    if tree_ticks(h, no_marks[h], 0)[0] is None: fails.append(f"a tree of height {h} with no marks in the formula's room")
# so on a tree a mark buys one penny of room at most, and at height five one mark buys it
if tree_ticks(5, 7, 3) != [None, 241, 183, 167]: fails.append("seven pennies on the tree of height five")
if tree_ticks(5, 8, 2) != [190, 168, 156]: fails.append("eight pennies on the tree of height five")
if tree_ticks(6, 7, 0, burn=True)[0] is not None: fails.append("seven pennies do a tree of height six")

# ticks. The fewest for each budget of marks, and the fewest marks at two ticks a node.
TREE_TICKS = {(2, 4): [10], (2, 5): [9], (3, 5): [29, 25], (3, 6): [24],
              (4, 6): [84, 68, 64, 60, 58, 56], (4, 7): [63, 59, 55], (4, 8): [54]}
for (h, S), want in TREE_TICKS.items():
    N = 2 ** (h + 1) - 1
    if tree_ticks(h, S, len(want) - 1) != want: fails.append(f"ticks on the tree of height {h} with {S} pennies")
    if want[-1] != 2 * N - S or (len(want) > 1 and want[-2] == want[-1]): fails.append(f"the fastest pace on the tree of height {h}")
if tree_ticks(4, 6, 10, alone=True) != [None, 115, 99, 83, 79, 75, 71, 67, 65, 63, 61]: fails.append("the clean finish on the tree of height four")

# The wall at the fastest pace. On the strip, at two ticks a square, S pennies and M marks do exactly
# S(S+1)/2 + (S-1)M squares. On a tree the same count is a ceiling: a play at two ticks a node has
# N <= S(S+1)/2 + (S-1)M. It holds for the fewest marks the search above found, and for the larger
# searches run while writing: (height, pennies) -> fewest marks at two ticks a node.
FASTEST = {(2, 4): 0, (2, 5): 0, (3, 5): 1, (3, 6): 0, (4, 6): 5, (4, 7): 2, (4, 8): 0,
           (5, 7): 13, (5, 8): 9, (5, 9): 5, (5, 10): 3, (5, 11): 2, (5, 12): 1, (5, 13): 0,
           (6, 8): 27, (6, 9): 20, (6, 10): 14, (6, 11): 11, (6, 12): 9, (6, 13): 8, (6, 14): 7, (6, 15): 5,
           (6, 16): 3, (6, 17): 1, (6, 18): 0, (7, 9): 54, (7, 10): 41, (7, 11): 32, (7, 12): 29, (7, 13): 26,
           (8, 10): 103}
for (h, S), want in TREE_TICKS.items():
    if FASTEST[(h, S)] != len(want) - 1: fails.append(f"the marks at the fastest pace, height {h} with {S} pennies")
for (h, S), marks in FASTEST.items():
    if 2 ** (h + 1) - 1 > S * (S + 1) // 2 + (S - 1) * marks: fails.append(f"the wall at the fastest pace, height {h} with {S} pennies")
    if (h, S + 1) in FASTEST and FASTEST[(h, S + 1)] > marks: fails.append(f"a penny more needs more marks, height {h}")
# with no marks the fastest pace needs 4, 6, 8, 13, 18 pennies for heights two to six; the count alone would allow 4, 5, 8, 11, 16
no_mark_room = {h: min(S for (k, S), marks in FASTEST.items() if k == h and marks == 0) for h in range(2, 7)}
by_count = {h: next(S for S in range(1, 99) if S * (S + 1) // 2 >= 2 ** (h + 1) - 1) for h in range(2, 7)}
if no_mark_room != {2: 4, 3: 6, 4: 8, 5: 13, 6: 18} or by_count != {2: 4, 3: 5, 4: 8, 5: 11, 6: 16}: fails.append("the room the fastest pace takes with no marks")

# ---------------- tables ----------------
# A triangle of height h takes h + 2 pennies with marks to burn and no fewer; a square of side n takes n + 1.
for h in range(1, 6):
    T = triangle(h)
    if ticks(T, (h, 0), h + 1, 0, burn=True)[0] is not None: fails.append(f"{h + 1} pennies do a triangle of height {h}")
    if ticks(T, (h, 0), h + 2, 0, burn=True)[0] is None: fails.append(f"{h + 2} pennies do not do a triangle of height {h}")
for n in range(2, 6):
    Q = square(n)
    if ticks(Q, (n - 1, n - 1), n, 0, burn=True)[0] is not None: fails.append(f"{n} pennies do a square of side {n}")
    if ticks(Q, (n - 1, n - 1), n + 1, 0, burn=True)[0] is None: fails.append(f"{n + 1} pennies do not do a square of side {n}")
TRIANGLE_TICKS = {(2, 4): [8], (3, 5): [17, 15], (3, 6): [14], (4, 6): [32, 26, 24], (4, 7): [23],
                  (5, 7): [None, 41, 37, 35], (5, 8): [36, 34], (5, 9): [33]}
for (h, S), want in TRIANGLE_TICKS.items():
    N = (h + 1) * (h + 2) // 2
    if ticks(triangle(h), (h, 0), S, len(want) - 1) != want: fails.append(f"ticks on the triangle of height {h} with {S} pennies")
    if want[-1] != 2 * N - S: fails.append(f"the fastest pace on the triangle of height {h}")
# a clean finish with no marks takes h + ginv(h) pennies on a triangle (Chan and others): 5, 6, 7 for heights 2, 3, 4
TRIANGLE_CLEAN = {(2, 4): [None, 13, 11], (2, 5): [13, 11], (3, 5): [None, 27, 25, 21, 19], (3, 6): [27, 23, 21, 19],
                  (4, 6): [None, 51, 45, 39, 33, 31, 29], (4, 7): [47, 41, 37, 31, 29]}
for (h, S), want in TRIANGLE_CLEAN.items():
    if ticks(triangle(h), (h, 0), S, len(want) - 1, alone=True) != want: fails.append(f"the clean finish on the triangle of height {h} with {S} pennies")
    if (want[0] is None) != (S < h + ginv(h)): fails.append(f"the room a clean finish takes on the triangle of height {h}")
SQUARE_TICKS = {(2, 3): [5], (3, 4): [None, None, 18, 16, 14], (3, 5): [15, 13], (3, 6): [12],
                (4, 6): [None, 40, 34, 30, 26], (4, 7): [27, 27, 25], (4, 8): [24]}
for (n, S), want in SQUARE_TICKS.items():
    if ticks(square(n), (n - 1, n - 1), S, len(want) - 1) != want: fails.append(f"ticks on the square of side {n} with {S} pennies")
    if want[-1] != 2 * n * n - S: fails.append(f"the fastest pace on the square of side {n}")
# with no marks a triangle takes 4, 5, 6, 8 pennies for heights two to five and a square 3, 5, 7, 8 for sides two to five
if ticks(square(5), (4, 4), 7, 0)[0] is not None or ticks(square(5), (4, 4), 8, 1) != [84, 62]: fails.append("the square of side five")

# folding: whatever does the tree does the triangle of its height, and whatever does the square does the
# triangle in its far corner, with no more pennies, marks or ticks
def no_dearer(cheap, dear): return all(d is None or (c is not None and c <= d) for c, d in zip(cheap, dear))
for (h, S), want in TREE_TICKS.items():
    if not no_dearer(ticks(triangle(h), (h, 0), S, len(want) - 1), want): fails.append(f"the triangle of height {h} is dearer than the tree")
for (n, S), want in SQUARE_TICKS.items():
    if not no_dearer(ticks(triangle(n - 1), (n - 1, 0), S, len(want) - 1), want): fails.append(f"the triangle in the corner is dearer than the square of side {n}")
def fold(h):
    """the cell under each node of the tree of height h"""
    cell = {1: (h, 0)}
    for v in range(1, 2 ** h): cell[2 * v] = (cell[v][0] - 1, cell[v][1]); cell[2 * v + 1] = (cell[v][0] - 1, cell[v][1] + 1)
    return cell
for h in range(1, 7):
    cell = fold(h); T = tree(h); P = triangle(h)
    if set(cell.values()) != set(P) or any(sorted(cell[u] for u in T[v]) != sorted(P[cell[v]]) for v in T):
        fails.append(f"the fold of the tree of height {h}")

# ---------------- marks to burn: the least room and the fastest pace at once ----------------
# Put the nodes on once each in an order that never needs more than S - 1 of them at a time, and lift a
# penny nobody needs any more only when the board is full and the next node is due. Every node goes on
# once, the board ends full, and the play takes 2N - S ticks.
def burn_play(needs, order, S):
    users = Counter(u for v in order for u in needs[v]); board = []; script = []
    for v in order:
        if len(board) == S:
            spare = [u for u in board if users[u] == 0 and u not in needs[v]]
            if not spare: return None
            free = [u for u in spare if all(w in board for w in needs[u])]
            u = (free or spare)[0]; board.remove(u); script.append(("-", u))
        board.append(v); script.append(("+", v))
        for u in needs[v]: users[u] -= 1
    return script
def post_order(h, v=1): return [v] if v >= 2 ** h else post_order(h, 2 * v) + post_order(h, 2 * v + 1) + [v]
for h in range(1, 9):
    T = tree(h); N = len(T); order = post_order(h)
    for S in sorted({h + 2, h + 3, 2 * h + 1, N // 2, N} & set(range(h + 2, N + 1))):
        script = burn_play(T, order, S); end = script and run(T, script, S)
        if not end or 1 not in end[0] or len(end[0]) != S or len(script) != 2 * N - S:
            fails.append(f"marks to burn on the tree of height {h} with {S} pennies")
for h in range(1, 9):
    T = triangle(h); N = len(T); order = sorted(T)
    for S in sorted({h + 2, h + 3, N // 2, N} & set(range(h + 2, N + 1))):
        script = burn_play(T, order, S); end = script and run(T, script, S)
        if not end or (h, 0) not in end[0] or len(end[0]) != S or len(script) != 2 * N - S:
            fails.append(f"marks to burn on the triangle of height {h} with {S} pennies")
for n in range(2, 10):
    Q = square(n); N = n * n; order = sorted(Q)
    for S in sorted({n + 1, n + 2, N // 2, N} & set(range(n + 1, N + 1))):
        script = burn_play(Q, order, S); end = script and run(Q, script, S)
        if not end or (n - 1, n - 1) not in end[0] or len(end[0]) != S or len(script) != 2 * N - S:
            fails.append(f"marks to burn on the square of side {n} with {S} pennies")

# ---------------- no marks: the least room, in about three to the height ticks ----------------
# A play of the tree with no marks, in the least room there is, written out move by move. From the node v
# walk down to the right m times; do the left-hand subtree at each step and leave its root on; do the
# subtree at the bottom of the walk; climb the walk as a strip, Bennett's way; then undo everything below.
# A move is +v to put a penny on v and -v to take it off, and both need the two children of v held.
def strip_alone(nodes):
    """Leave a penny alone on the last of nodes, a chain whose first node rests on pennies that stay."""
    if len(nodes) == 1: return [nodes[0]]
    half = 1
    while 2 * half < len(nodes): half *= 2
    low = strip_alone(nodes[:half])
    return low + strip_alone(nodes[half:]) + [-x for x in reversed(low)]
def strip_reach(nodes):
    """Put a penny on the last of nodes, the same chain, with one penny fewer than strip_alone needs."""
    if not nodes: return []
    half = 1
    while 2 * half <= len(nodes): half *= 2
    return strip_alone(nodes[:half]) + strip_reach(nodes[half:])
def walk(v, m):
    spine = [v]
    for _ in range(m): spine.append(2 * spine[-1] + 1)
    return spine
def clean_play(v, h, climb=strip_alone):
    """From nothing at or below v to a penny on v alone; v is the root of a tree of height h."""
    if h == 0: return [v]
    k = g(ginv(h) - 1); m = h - k
    spine = walk(v, m)
    down = []
    for i in range(m): down += clean_play(2 * spine[i], h - 1 - i, climb)
    down += clean_play(spine[m], k, climb)
    return down + climb(spine[m - 1::-1]) + [-x for x in reversed(down)]
def reach_play(v, h):
    """From nothing at or below v to a board with a penny on v, in two pennies fewer than the tree one taller."""
    k = g(ginv(h + 1) - 1); m = h + 1 - k
    spine = walk(v, m - 1)
    down = []
    for i in range(m - 1): down += clean_play(2 * spine[i], h - 1 - i)
    down += clean_play(spine[m - 1], k)
    return down + strip_reach(spine[m - 2::-1] if m >= 2 else [])
def referee(h, play):
    """Ticks, the most pennies down at once and the last board; None if a move breaks the rules."""
    held = set(); most = 0
    for move in play:
        v = abs(move)
        if not 1 <= v < 2 ** (h + 1): return None
        if v < 2 ** h and not (2 * v in held and 2 * v + 1 in held): return None
        if (move > 0) == (v in held): return None
        held ^= {v}; most = max(most, len(held))
    return len(play), most, held
def strip_ticks(n): return 1 if n == 1 else 2 * strip_ticks(1 << (n - 1).bit_length() - 1) + strip_ticks(n - (1 << (n - 1).bit_length() - 1))
def clean_ticks(h, memo={0: 1}):
    if h not in memo:
        k = g(ginv(h) - 1)
        memo[h] = 2 * sum(clean_ticks(j) for j in range(k, h)) + 2 * clean_ticks(k) + strip_ticks(h - k)
    return memo[h]
CLEAN_TICKS = [1, 5, 21, 65, 199, 599, 2397, 7193, 21583, 64751]
for h in range(10):
    done = referee(h, clean_play(1, h))
    if done is None or done != (CLEAN_TICKS[h], h + ginv(h), {1}): fails.append(f"the play of the tree of height {h} with no marks, root left alone")
    if clean_ticks(h) != CLEAN_TICKS[h]: fails.append(f"the count of that play at height {h}")

# In ch22_toll.v, chainable_three takes the first node, then the
# last two, then lifts the first. The book's other walk splits 2+1.
def early_climb(nodes):
    if len(nodes) == 3:
        a, b, c = nodes
        return [a, b, c, -b, -a]
    return strip_alone(nodes)


for h, duration in enumerate((1, 5, 21, 65, 197, 595)):
    if referee(h, clean_play(1, h, early_climb)) != (duration, h + ginv(h), {1}):
        fails.append(f"the Coq three-link split at height {h}")

for h in range(1, 10):
    done = referee(h, reach_play(1, h))
    if done is None or done[1] != h - 1 + ginv(h + 1) or 1 not in done[2] or 2 * done[0] >= clean_ticks(h + 1):
        fails.append(f"the play that reaches the root of the tree of height {h} with no marks")
# its length for every height: under 3^(h+1) (4/3)^(ginv(h)-1), and under 3.29 times 3^h as far as height 133,
# which is under 1.1 (N + 1)^(log2 3) for a tree of N nodes
# Check both endpoints of the printed range. If m-1 has leading bit
# 2^j, the clean strip recurrence adds twice 3^j. Reading the same
# binary digits in base three therefore gives (s(m)-1)/2.
by_difference = [1]
for h in range(301):
    jumps = ginv(h) - 1
    copy_clock = 3 ** (h - jumps) * 4 ** jumps
    if not copy_clock <= clean_ticks(h) <= 7 * copy_clock - (2*h*h + 6*h + 6):
        fails.append(f"threshold clock sandwich at height {h}")
    if h >= 134 and clean_ticks(h) <= 4 * 3 ** h:
        fails.append(f"four times three to the height after the 134 threshold, height {h}")
    if h:
        m = h - g(jumps)
        climb = 1 + 2 * int(format(m-1, "b"), 3)
        if m == 1:
            by_difference.append(4 * by_difference[-1] + 1)
        else:
            previous = 1 + 2 * int(format(m-2, "b"), 3)
            by_difference.append(3 * by_difference[-1] + climb - previous)
        if 2**ginv(h) >= 8*h:
            fails.append(f"delta below three plus log base two of height {h}")
    if by_difference[h] != clean_ticks(h):
        fails.append(f"difference and sum clocks disagree at height {h}")
    if (clean_ticks(h) + 2) * 3**jumps > 3**(h+1) * 4**jumps:
        fails.append(f"the bound on the play at height {h}")
    if h >= 1 and clean_ticks(h) < 3 * clean_ticks(h - 1): fails.append(f"the play grows threefold a level, height {h}")
    if clean_ticks(h) > (2 ** (h + 1) - 1) ** 2: fails.append(f"the play is longer than the square of the tree's size, height {h}")
if len(by_difference) != 301 or by_difference[-1] != clean_ticks(300):
    fails.append("the last printed height must be included")
if 3**200 >= 2**317:
    fails.append("log base two of three is below 1.585")
if any(100 * clean_ticks(h) >= 329 * 3 ** h for h in range(134)): fails.append("3.29 times three to the height, to height 133")
if not (clean_ticks(134) == 4 * clean_ticks(133) + 1 and clean_ticks(6) == 4 * clean_ticks(5) + 1): fails.append("the step where the room grows")
# the series used in the proof: the sum over i >= 2 of 3^(ceil(log2 i) - i) is under 1
from fractions import Fraction
# For 2^j < i <= 2^(j+1), the first term is 3^(j-2^j). The block
# costs at most 3/2 times this, and successive block bounds have ratio
# 3^(1-2^j) <= 3^-7 from j=3 on.
prefix = sum(Fraction(3 ** (i-1).bit_length(), 3**i) for i in range(2, 9))
tail = Fraction(3, 2*3**5) / (1 - Fraction(1, 3**7))
if prefix != Fraction(229, 243) or tail >= Fraction(1, 100) or prefix + tail >= Fraction(95, 100):
    fails.append("the first seven terms and infinite tail in the tree estimate")
if not sum(Fraction(3 ** (i - 1).bit_length(), 3 ** i) for i in range(2, 200)) < Fraction(95, 100): fails.append("the series in the proof")

# the fewest ticks there are for the root left alone in the least room with no marks, by search, heights one to four
if [tree_ticks(h, h + ginv(h), 0, alone=True)[0] for h in range(1, 5)] != [5, 17, 53, 155]: fails.append("the fewest ticks for a clean finish in the least room")

# ---------------- what the last penny costs ----------------
# With marks to burn a tree of height h takes h + 2 pennies; with none it takes one more from height five.
# So how many marks does h + 2 take? One at heights five and six, and one more for every level after that.
# The plays below do it in h - 5 marks from height six up; the floor is argued in the math spec from the
# search above, which found no play of the tree of height five with seven pennies and no marks.
def judge(h, play):
    """Like referee, but a penny may come off with a child missing, for a mark. Returns the marks too."""
    held = set(); most = marks = 0
    for move in play:
        v = abs(move)
        if not 1 <= v < 2 ** (h + 1): return None
        ready = v >= 2 ** h or (2 * v in held and 2 * v + 1 in held)
        if (move > 0) == (v in held) or (move > 0 and not ready): return None
        if move < 0 and not ready: marks += 1
        held ^= {v}; most = max(most, len(held))
    return len(play), most, held, marks
def one_mark_clean(v, m):
    """A penny on v alone for one mark: do the left half and leave its root, reach the right half's root,
    put v on, lift the left root for the mark, and undo the right half."""
    right = reach_play(2 * v + 1, m - 1)
    return clean_play(2 * v, m - 1) + right + [v, -2 * v] + [-x for x in reversed(right)]
def last_penny_play(k):
    """The root of the tree of height k with k + 2 pennies, for k from 5 to 35."""
    spine = walk(1, k - 4)                      # x_k, ..., x_4
    play = []
    for j in range(k, 4, -1):
        left = 2 * spine[k - j]                 # the left child of x_j, a tree of height j - 1
        play += one_mark_clean(left, j - 1) if j >= 7 else clean_play(left, j - 1)
    return play + one_mark_clean(spine[k - 4], 4) + strip_reach(spine[k - 5::-1])
if judge(4, one_mark_clean(1, 4))[1:] != (6, {1}, 1): fails.append("a clean finish of the tree of height four with six pennies and one mark")
for m in range(6, 10):
    if judge(m, one_mark_clean(1, m))[1:] != (m + 3, {1}, 1): fails.append(f"a clean finish of the tree of height {m} with one mark")
for k in range(5, 11):
    ticks_k, most, held, marks = judge(k, last_penny_play(k))
    if most != k + 2 or 1 not in held or marks != max(k - 6, 0) + 1: fails.append(f"the last penny at height {k}")
    if len(held) > k + 1: fails.append(f"a slot to spare at the end, height {k}")
# the same count for every height to 35, each part judged alone: the pennies held outside a part plus the
# most it has down itself never pass k + 2, and the walk up at the end is at most 31 nodes for 5 pennies
def room_of(play_height, play): return judge(play_height, play)[1]
part_room = {("clean", j): h_room for j in range(0, 6) for h_room in [room_of(j, clean_play(1, j))]}
part_room[("mark", 4)] = room_of(4, one_mark_clean(1, 4))
for k in range(5, 36):
    marks = 0; outside = 0; fits = True
    for j in range(k, 4, -1):
        if j >= 7: need = (j - 1) + 3; marks += 1          # one_mark_clean on a tree of height j - 1 >= 6
        else: need = part_room[("clean", j - 1)]
        fits &= outside + need <= k + 2; outside += 1
    fits &= outside + part_room[("mark", 4)] <= k + 2; marks += 1; outside += 1
    fits &= (k - 4) <= 2 ** (k + 2 - outside) - 1
    if not fits or marks != (k - 5 if k >= 6 else 1): fails.append(f"the last penny at height {k}, part by part")

# ---------------- the butterfly in rounded arithmetic ----------------
def fl(x, p):
    """the whole number x rounded to p leading binary digits, ties to the even neighbour"""
    if x == 0: return 0
    sign = 1 if x > 0 else -1; x = abs(x); e = x.bit_length() - p
    if e <= 0: return sign * x
    q, r = x >> e, x & ((1 << e) - 1); half = 1 << (e - 1)
    if r > half or (r == half and q & 1): q += 1
    return sign * (q << e)
def forgotten(p, gap):
    """the pairs (a, b), a with p digits and b with p digits gap places lower, sent to (fl(a + b), fl(a - b)):
    how many outputs, and the bits forgotten on average"""
    top = 3 * p
    A = [m << top for m in range(1 << (p - 1), 1 << p)]; B = [m << (top - gap) for m in range(1 << (p - 1), 1 << p)]
    out = Counter((fl(a + b, p), fl(a - b, p)) for a in A for b in B)
    return len(out), sum(c * log2(c) for c in out.values()) / (len(A) * len(B))
if [forgotten(4, gap)[0] for gap in range(9)] != [52, 56, 32, 20, 13, 9, 8, 8, 8]: fails.append("the outputs of the four-digit butterfly")
for p in range(3, 9):
    # two numbers of a size: a pair is forgotten into another only when the sum is odd, so half a bit at most
    same = forgotten(p, 0)[1]
    if not 0 < same < 0.5: fails.append(f"numbers of a size, {p} digits")
    # the smaller number p + 2 places down or more is forgotten whole: its p - 1 free digits
    for gap in (p + 2, p + 3, 2 * p):
        if forgotten(p, gap) != (1 << (p - 1), p - 1): fails.append(f"a small number beside a big one, {p} digits")
    # and nearer than that some of it survives
    if forgotten(p, p + 1)[0] <= 1 << (p - 1): fails.append(f"the gap of {p + 1} places, {p} digits")
    # the forgetting grows with the gap
    grows = [forgotten(p, gap)[1] for gap in range(1, p + 3)]
    if any(a > b for a, b in zip(grows, grows[1:])): fails.append(f"forgetting does not grow with the gap, {p} digits")
if abs(forgotten(8, 0)[1] - 0.5) > 0.02: fails.append("numbers of a size forget half a bit for long numbers")

# Rounding inside a step that can be undone forgets nothing. A turn through an angle is three shears,
# x += round(c y), y += round(s x), x += round(c y), and each shear is undone by subtracting what it added.
def shear_turn(x, y, c, s, mod):
    x = (x + round(c * y)) % mod; y = (y + round(s * x)) % mod; x = (x + round(c * y)) % mod
    return x, y
def shear_back(x, y, c, s, mod):
    x = (x - round(c * y)) % mod; y = (y - round(s * x)) % mod; x = (x - round(c * y)) % mod
    return x, y
for c, s in ((-0.41421356, 0.70710678), (-0.19891237, 0.38268343), (0.3, -0.9)):
    mod = 64; images = set()
    for x in range(mod):
        for y in range(mod):
            u, v = shear_turn(x, y, c, s, mod); images.add((u, v))
            if shear_back(u, v, c, s, mod) != (x, y): fails.append("a rounded shear is not undone")
    if len(images) != mod * mod: fails.append("three rounded shears forget something")

print("failures:", len(fails))
for f in fails: print("  ", f)
