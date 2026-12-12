"""Checks of the countable claims in chapter twenty-two of the book: pennies on a strip.

Squares 1, 2, 3, ... with square 0 always held. A penny goes on square k only while square k - 1
holds one; it comes off square k for nothing while square k - 1 holds one, and otherwise coming off
is a merge. S pennies, M merges, every move one tick. The checks try every small case by searching
the whole game. The last part plays the same game on the graph of the eight-point transform, runs the
transform in place, and counts what sorting networks merge."""
from collections import deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
import random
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

@lru_cache(maxsize=None)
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
    # between the walls: the cost of the next square never falls, and four ticks a square ends at
    # C(S+1, 3) + S + (C(S-1, 2) + 1) M
    for M in range(mmax + 1):
        nmax = 2 ** S - 1 + M * 2 ** (S - 2)
        if nmax > cap: continue
        cost = {N: T[M][N] - T[M][N - 1] for N in range(2, nmax + 1)}
        if any(cost[N] > cost[N + 1] for N in range(2, nmax)): fails.append(f"the staircase steps down S={S} M={M}")
        nlin = S * (S + 1) // 2 + (S - 1) * M
        four = comb(S + 1, 3) + S + (comb(S - 1, 2) + 1) * M
        for N in range(nlin + 1, nmax + 1):
            if (cost[N] == 4) != (N <= four): fails.append(f"four-tick stretch S={S} M={M} N={N}")

# ---------------- the merge-free game: Bennett's (3^S - 1)/2 ticks reach 2^S - 1, and fewer do from S = 4 ----------------
for S, cap in [(2, 3), (3, 7), (4, 15), (5, 31)]:
    T = fewest_ticks(S, cap, 0)
    bennett = (3 ** S - 1) // 2
    if T[0][cap] > bennett: fails.append(f"slower than Bennett S={S}")
    if S >= 4 and T[0][cap] >= bennett: fails.append(f"not faster than Bennett S={S}")
    if S <= 3 and T[0][cap] != bennett: fails.append(f"Bennett not optimal S={S}")
    # the staircase the chapter reports for five pennies: 2 ticks a square to 15, 4 to 25, 6 to 28, 8 to 30, 10 for 31
    if S == 5 and [T[0][N] for N in (15, 25, 28, 30, 31)] != [25, 65, 83, 99, 109]: fails.append("staircase S=5")

# ---------------- the ceiling for every S: the wall number of a board ----------------
# Read a board from its farthest penny down, with p pennies in hand. A penny is pinned when the pennies
# below it, playing with one penny fewer, cannot reach the square on its left for free. The free reach is
# 2^p - 1 with nothing pinned and c + 2^(p - q) - 1 with q pinned pennies, the highest on c.
@lru_cache(maxsize=None)
def pinned(board, p):
    """(pinned pennies, free reach) of an increasing tuple of squares held under a budget of p pennies"""
    if not board: return (), 2 ** p - 1
    top, rest = board[-1], board[:-1]
    below, reach = pinned(rest, p - 1)
    if reach >= top - 1: return pinned(rest, p)
    return below + (top,), top + 2 ** (p - 1 - len(below)) - 1

def wall(board, S):
    pins, _ = pinned(board, S)
    if not pins: return 2 ** S - 1
    if len(pins) == 1: return pins[0] + 2 ** (S - 1) - 1
    return max(2 ** S - 1, pins[-1] + 2 ** (S - 2) - 1)

def check_wall_number(board, S, top_square):
    """the three facts on one board; returns the largest rise of the wall number at a merge"""
    w, held, n, rise_max = wall(board, S), set(board), len(board), 0
    if w < 2 ** S - 1 or w < pinned(board, S)[1]: fails.append(f"wall number too small S={S} {board}")
    if board and pinned(board, S)[1] < board[-1]: fails.append(f"free reach short of a penny S={S} {board}")
    for k in range(1, top_square + 2):
        left = k == 1 or k - 1 in held
        if k not in held and left and n < S and wall(tuple(sorted(held | {k})), S) != w:
            fails.append(f"a placement moved the wall number S={S} {board} k={k}")
        if k in held:
            rise = wall(tuple(x for x in board if x != k), S) - w
            if left and rise != 0: fails.append(f"a free removal moved the wall number S={S} {board} k={k}")
            if rise > 2 ** (S - 2): fails.append(f"a removal moved the wall number too far S={S} {board} k={k}")
            if not left: rise_max = max(rise_max, rise)
    return rise_max

# every board of up to S pennies on a strip that runs two marks past the wall
for S, cap in [(2, 6), (3, 12), (4, 24)]:
    best = 0
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            best = max(best, check_wall_number(board, S, cap))
    if best != 2 ** (S - 2): fails.append(f"a merge never moves the wall number its full step S={S}: {best}")
# boards drawn at random for more pennies, the same every run
rng = random.Random(22)
for S, cap, draws in [(5, 60, 6000), (6, 110, 4000), (7, 200, 3000), (8, 380, 2000)]:
    for _ in range(draws):
        board = tuple(sorted(rng.sample(range(1, cap + 1), rng.randint(1, S))))
        check_wall_number(board, S, cap)
# the free reach is what a search of the merge-free game finds: free moves are reversible, so the boards
# fall into classes, and the farthest square of a board's class is its free reach (cut off at the strip's end)
# and the pinned pennies name the class: one pinned set to a class, the pinned board itself in it
def squares(state): return tuple(i + 1 for i in range(state.bit_length()) if state >> i & 1)
for S, cap in [(2, 8), (3, 14), (4, 20)]:
    seen, named = {}, set()
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            start = sum(1 << (i - 1) for i in board)
            if start in seen: continue
            group, dq, far = {start}, deque([start]), 0
            while dq:
                s = dq.popleft(); far = max(far, s.bit_length())
                for t, merge, _ in moves(s, S, cap):
                    if not merge and t not in group: group.add(t); dq.append(t)
            for s in group: seen[s] = far
            pins = {pinned(squares(s), S)[0] for s in group}
            if len(pins) != 1: fails.append(f"a free move changed the pinned pennies S={S} {board}")
            name = pins.pop()
            if name in named: fails.append(f"two classes with the same pinned pennies S={S} {name}")
            named.add(name)
            if far < cap and sum(1 << (i - 1) for i in name) not in group:
                fails.append(f"a board that cannot be walked to its pinned pennies S={S} {board}")
    for n in range(S + 1):
        for board in combinations(range(1, cap + 1), n):
            start = sum(1 << (i - 1) for i in board)
            if seen[start] != min(cap, pinned(board, S)[1]): fails.append(f"free reach S={S} {board}")

# ---------------- the time law between the walls: the recipe and the price list ----------------
# clean(n, S): fewest ticks that leave one penny alone on square n, S pennies, no mark (Knill's recursion):
#   put a penny alone on m with all S, one alone on n above it with S - 1, take m off with S - 1.
# hold(n, S): fewest ticks to hold square n, no mark: a penny alone on m with all S, then hold n above it with S - 1.
# lone(a, S, M) and toll(n, S, M): the same with up to M marks. A mark buys one more round: put a penny alone
#   g squares above the lone penny with S - 1 pennies and lift the lower one, one tick and one mark.
INF = float("inf")

@lru_cache(maxsize=None)
def clean(n, S):
    if n == 0: return 0
    if S <= 0: return INF
    if n == 1: return 1
    return min([clean(m, S) + clean(m, S - 1) + clean(n - m, S - 1) for m in range(1, n)])

@lru_cache(maxsize=None)
def hold(n, S):
    if n == 0: return 0
    if S <= 0: return INF
    return min(clean(m, S) + hold(n - m, S - 1) for m in range(1, n + 1))

@lru_cache(maxsize=None)
def lone(a, S, M):
    best = clean(a, S)
    if M >= 1:
        best = min([best, lone(a, S, M - 1)] + [lone(a - g, S, M - 1) + clean(g, S - 1) + 1 for g in range(1, a)])
    return best

@lru_cache(maxsize=None)
def toll(n, S, M):
    return min(lone(a, S, M) + hold(n - a, S - 1) for a in range(1, n + 1))

@lru_cache(maxsize=None)
def prices(S):
    """the price list for S pennies, cheapest first: the list for S - 1 pennies shuffled together with the
    list of sums (i-th price here plus i-th price there)"""
    if S == 1: return (1,)
    prev = prices(S - 1); out = []; i = j = 0
    while len(out) < 2 * len(prev):
        u = out[i] + prev[i] if i < len(out) and i < len(prev) else INF
        v = prev[j] if j < len(prev) else INF
        if v <= u: out.append(v); j += 1
        else: out.append(u); i += 1
    return tuple(out)

def price_list(S, M):
    """every square's price: the lists for S, S - 1, ..., 1 pennies, and for each mark one more copy of the
    list for S - 1 pennies with its single 1 raised to 2"""
    marked = [2 if x == 1 else x for x in prices(S - 1)] if S >= 2 else []
    return sorted(sum((list(prices(p)) for p in range(1, S + 1)), []) + marked * M)

def fewest_ticks_alone(S, cap, mmax):
    """K[M][a]: fewest ticks until the board is one penny alone on square a, with at most M merges"""
    K = [[None] * (cap + 1) for _ in range(mmax + 1)]
    dist = {(0, 0): 0}; dq = deque([(0, 0)])
    while dq:
        s, m = dq.popleft(); d = dist[(s, m)]
        if s and s & (s - 1) == 0:
            for mm in range(m, mmax + 1):
                if K[mm][s.bit_length()] is None: K[mm][s.bit_length()] = d
        for t, merge, _ in moves(s, S, cap):
            nm = m + merge
            if nm > mmax or (t, nm) in dist: continue
            dist[(t, nm)] = d + 1; dq.append((t, nm))
    return K

# the recipe is what the search finds, square by square, for holding a square and for one penny alone
for S, cap, mmax in [(1, 4, 3), (2, 12, 6), (3, 20, 5), (4, 31, 4), (5, 39, 1)]:
    T = fewest_ticks(S, cap, mmax); K = fewest_ticks_alone(S, cap, mmax)
    for M in range(mmax + 1):
        for N in range(1, cap + 1):
            want = toll(N, S, M); alone = lone(N, S, M)
            if T[M][N] != (None if want == INF else want): fails.append(f"recipe S={S} M={M} N={N}: {T[M][N]} {want}")
            if K[M][N] != (None if alone == INF else alone): fails.append(f"lone recipe S={S} M={M} N={N}")

# the recipe is the price list: the N cheapest prices, and the two walls are the list's two ends
for S in range(1, 10):
    for n in range(1, 2 ** (S - 1) + 2):
        want = sum(prices(S)[:n]) if n <= len(prices(S)) else INF
        if clean(n, S) != want: fails.append(f"clean price list S={S} n={n}")
    if list(prices(S)) != sorted(prices(S)): fails.append(f"price list out of order S={S}")
for S in range(1, 9):
    for M in range(4):
        pl = price_list(S, M)
        if len(pl) != (1 if S == 1 else 2 ** S - 1 + M * 2 ** (S - 2)): fails.append(f"price list length S={S} M={M}")
        if S >= 2 and sum(1 for x in pl if x <= 2) != S * (S + 1) // 2 + (S - 1) * M: fails.append(f"cheap prices S={S} M={M}")
        if S >= 2 and pl.count(4) != comb(S, 3) + comb(S - 2, 2) * M: fails.append(f"prices of four S={S} M={M}")
        for N in range(1, len(pl) + 2):
            want = sum(pl[:N]) if N <= len(pl) else INF
            if toll(N, S, M) != want: fails.append(f"price list S={S} M={M} N={N}")
if prices(5) != (1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 6, 6, 8, 8, 10): fails.append("price list for five pennies")
# a play that has to end clean, one penny alone and the rest in hand: its own list and one raised copy of
# the list before it for each mark, so its wall is 2^(S-1) + M 2^(S-2)
for S in range(2, 9):
    for M in range(4):
        cl = sorted(list(prices(S)) + [2 if x == 1 else x for x in prices(S - 1)] * M)
        if len(cl) != 2 ** (S - 1) + M * 2 ** (S - 2): fails.append(f"clean list length S={S} M={M}")
        for a_ in range(1, len(cl) + 2):
            want = sum(cl[:a_]) if a_ <= len(cl) else INF
            if lone(a_, S, M) != want: fails.append(f"clean list S={S} M={M} a={a_}")
# the prices of the last square, three to seven pennies, and the ticks to the wall the chapter reports;
# the six- and seven-penny rows were also found by searches too big for this file (427,562,462 boards for seven)
if [prices(S)[-1] for S in range(3, 8)] != [4, 6, 10, 14, 22]: fails.append("last prices")
if [toll(2 ** S - 1, S, 0) for S in range(2, 8)] != [4, 13, 38, 109, 302, 833]: fails.append("ticks to the wall")
if [toll(63 + 16 * M, 6, M) for M in (1, 2)] != [374, 446]: fails.append("ticks to the wall, six pennies with marks")

# the recipe played out move by move on the board
def play_clean(n, S, base):
    if n == 1: return [("+", base + 1)]
    m = min(range(1, n), key=lambda m: clean(m, S) + clean(m, S - 1) + clean(n - m, S - 1))
    back = [("-" if sign == "+" else "+", k) for sign, k in reversed(play_clean(m, S - 1, base))]
    return play_clean(m, S, base) + play_clean(n - m, S - 1, base + m) + back

def play_hold(n, S, base):
    if n == 0: return []
    m = min(range(1, n + 1), key=lambda m: clean(m, S) + hold(n - m, S - 1))
    return play_clean(m, S, base) + play_hold(n - m, S - 1, base + m)

def play_lone(a, S, M):
    if M == 0 or lone(a, S, M) == lone(a, S, M - 1): return play_lone(a, S, M - 1) if M else play_clean(a, S, 0)
    g = min(range(1, a), key=lambda g: lone(a - g, S, M - 1) + clean(g, S - 1))
    return play_lone(a - g, S, M - 1) + play_clean(g, S - 1, a - g) + [("-", a - g)]

def play_toll(n, S, M):
    a = min(range(1, n + 1), key=lambda a: lone(a, S, M) + hold(n - a, S - 1))
    return play_lone(a, S, M) + play_hold(n - a, S - 1, a)

def run(script, S):
    """(board, marks) after the moves, or None if a move breaks the rules"""
    board = set(); marks = 0
    for sign, k in script:
        below = k == 1 or k - 1 in board
        if sign == "+":
            if k in board or not below or len(board) >= S: return None
            board.add(k)
        else:
            if k not in board: return None
            board.remove(k); marks += 0 if below else 1
    return board, marks

for S in range(1, 7):
    for M in range(3):
        for N in range(1, len(price_list(S, M)) + 1):
            script = play_toll(N, S, M); end = run(script, S)
            if end is None or N not in end[0] or end[1] > M or len(script) != toll(N, S, M):
                fails.append(f"the recipe does not play S={S} M={M} N={N}")

# The list prices a deadline: the fewest marks that reach square N within T ticks.
def ticks_by_count(N, S, M):
    """the N cheapest prices on the list for S pennies and M marks, added up price by price"""
    count = {}
    for p in range(1, S + 1):
        for c in prices(p): count[c] = count.get(c, 0) + 1
    for c in [2] + list(prices(S - 1))[1:]: count[c] = count.get(c, 0) + M
    total, left = 0, N
    for c in sorted(count):
        take = min(left, count[c]); total += take * c; left -= take
    return total if left == 0 else INF

def fewest_marks(N, S, T):
    lo, hi = 0, N
    while lo < hi:
        mid = (lo + hi) // 2
        if ticks_by_count(N, S, mid) <= T: hi = mid
        else: lo = mid + 1
    return lo

for S in range(2, 7):
    for M in range(3):
        for N in range(1, len(price_list(S, M)) + 2):
            if ticks_by_count(N, S, M) != toll(N, S, M): fails.append(f"counting the prices S={S} M={M} N={N}")
if [ticks_by_count(60, 6, M) for M in range(10)] != [264, 198, 172, 162, 152, 142, 132, 122, 114, 114]:
    fails.append("six pennies to square 60")
LINKS = 10 ** 6
if [fewest_marks(LINKS, 10, T) for T in (2 * LINKS - 10, 3 * LINKS, 4 * LINKS, 6 * LINKS, 10 * LINKS, 10 ** 12)] \
        != [111105, 55549, 22467, 11232, 5646, 3903]: fails.append("a million links in ten registers")
if ticks_by_count(LINKS, 10, 3903) != 14979728 or ticks_by_count(LINKS, 10, 3902) != INF:
    fails.append("a million links at the fewest marks")

# ---------------- wide graphs: the transform and the sorter ----------------
# The penny game on a graph: a penny goes on a node only while all its inputs hold pennies, comes off
# for nothing while they all do, and otherwise coming off is a merge. The input row is held for free.
def butterfly_graph(n):
    """the inputs of each node above the input row: layer l, wire i reads wires i and i ^ 2^(l-1) one layer down"""
    layers = n.bit_length() - 1
    return {(l, i): ([] if l == 1 else [(l - 1, i), (l - 1, i ^ (1 << (l - 1)))])
            for l in range(1, layers + 1) for i in range(n)}

def graph_marks(needs, S):
    """for every node, the fewest marks that put a penny on it with S pennies; absent if no play does"""
    nodes = sorted(needs); bit = {v: 1 << j for j, v in enumerate(nodes)}
    need = {v: sum(bit[u] for u in needs[v]) for v in nodes}
    dist = {0: 0}; dq = deque([0])
    while dq:
        s = dq.popleft(); d = dist[s]; n = bin(s).count("1")
        for v in nodes:
            ok = s & need[v] == need[v]
            if s & bit[v]: t, c = s ^ bit[v], 0 if ok else 1
            elif ok and n < S: t, c = s | bit[v], 0
            else: continue
            if t not in dist or d + c < dist[t]:
                dist[t] = d + c
                if c: dq.append(t)
                else: dq.appendleft(t)
    return {v: min(d for s, d in dist.items() if s & bit[v]) for v in nodes if any(s & bit[v] for s in dist)}

def run_graph(needs, script, S):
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

EIGHT = butterfly_graph(8); OUTPUTS = [(3, i) for i in range(8)]
three, four = graph_marks(EIGHT, 3), graph_marks(EIGHT, 4)
if any(v in three for v in OUTPUTS): fails.append("three pennies reach an output of the eight-point transform")
if any(four.get(v) != 0 for v in OUTPUTS): fails.append("four pennies do not reach every output for free")

def put(v):
    """put a penny on a node of the middle layer and take its two helpers off again: three pennies at the peak"""
    helpers = [("+", u) for u in EIGHT[v]]
    return helpers + [("+", v)] + [("-", u) for _, u in reversed(helpers)]
def take(v): return [(("-" if sign == "+" else "+"), u) for sign, u in reversed(put(v))]
script = []
for i in range(4):
    u, v = (2, i), (2, i ^ 4)
    script += put(u) + put(v) + [("+", (3, i)), ("+", (3, i ^ 4))]
    if i < 3: script += take(v) + take(u)
end = run_graph(EIGHT, script, 10)
if end is None or end[1] != 0 or not set(OUTPUTS) <= end[0]:
    fails.append("ten pennies do not hold all eight outputs for free")
# Nine cannot, marks or no marks: the last output goes on beside the other seven and its own two inputs.
if any(len(needs) != 2 or any(u in OUTPUTS for u in needs) for v, needs in EIGHT.items() if v in OUTPUTS):
    fails.append("an output of the eight-point transform does not read two nodes below the outputs")

# In place. A butterfly reads two registers and writes two: (a, b) -> (a + w b, a - w b). Modulo an odd
# prime it can be undone, so it may overwrite what it read, and the transform forgets nothing.
def transform(x, p, root):
    """the transform modulo p done on the registers themselves; returns the registers and the butterflies used"""
    n = len(x); bits = n.bit_length() - 1
    x = [x[int(format(i, f"0{bits}b")[::-1], 2)] for i in range(n)]   # which register is which: not a move
    used = []; size = 2
    while size <= n:
        for start in range(0, n, size):
            for k in range(size // 2):
                i, j, w = start + k, start + k + size // 2, pow(root, k * (n // size), p)
                x[i], x[j] = (x[i] + w * x[j]) % p, (x[i] - w * x[j]) % p
                used.append((i, j, w))
        size *= 2
    return x, used

def undo(y, used, p):
    y = list(y)
    for i, j, w in reversed(used):
        u, v = y[i], y[j]
        y[i], y[j] = (u + v) * pow(2, -1, p) % p, (u - v) * pow(2 * w, -1, p) % p
    n = len(y); bits = n.bit_length() - 1
    return [y[int(format(i, f"0{bits}b")[::-1], 2)] for i in range(n)]

rng = random.Random(22)
for n, p, root in [(4, 5, 2), (8, 17, 2), (16, 17, 3)]:
    if pow(root, n, p) != 1 or pow(root, n // 2, p) != p - 1: fails.append(f"not a root of unity n={n} p={p}")
    tests = list(product(range(p), repeat=n)) if p ** n < 1000 else [tuple(rng.randrange(p) for _ in range(n)) for _ in range(300)]
    images = set()
    for x in tests:
        y, used = transform(list(x), p, root)
        if y != [sum(x[j] * pow(root, j * k, p) for j in range(n)) % p for k in range(n)]:
            fails.append(f"not the Fourier transform n={n} p={p}")
        if tuple(undo(y, used, p)) != x: fails.append(f"the transform is not undone n={n} p={p}")
        if len(used) != n // 2 * (n.bit_length() - 1): fails.append(f"butterfly count n={n}")
        images.add(tuple(y))
    if len(images) != len(set(tests)): fails.append(f"the transform merged two inputs n={n} p={p}")
    for w in {w for _, _, w in used}:
        if len({((a + w * b) % p, (a - w * b) % p) for a in range(p) for b in range(p)}) != p * p:
            fails.append(f"a butterfly merged two pairs p={p} w={w}")

# On integers that wrap around at 2^k the plain butterfly (a, b) -> (a + b, a - b) is exactly two to one,
# and the transform built from it on n registers sends exactly 2^((n/2) log2 n) inputs to each output it
# reaches, once 2^k is at least n: one bit a butterfly, and none of it avoidable.
def plain_transform(x, m):
    x = list(x); n = len(x); span = 1
    while span < n:
        for i in range(n):
            if not i & span: x[i], x[i | span] = (x[i] + x[i | span]) % m, (x[i] - x[i | span]) % m
        span *= 2
    return tuple(x)

for k in range(1, 5):
    m = 1 << k; piles = {}
    for a, b in product(range(m), repeat=2):
        key = ((a + b) % m, (a - b) % m); piles[key] = piles.get(key, 0) + 1
    if set(piles.values()) != {2}: fails.append(f"the wraparound butterfly is not two to one k={k}")
for n, k in [(2, 1), (2, 3), (4, 2), (4, 3), (4, 4)]:
    m = 1 << k; piles = {}
    for x in product(range(m), repeat=n):
        y = plain_transform(x, m); piles[y] = piles.get(y, 0) + 1
    if set(piles.values()) != {2 ** (n // 2 * (n.bit_length() - 1))}: fails.append(f"wraparound transform piles n={n} k={k}")
# Eight registers of three bits: the map is additive, so every output it reaches has as many inputs as
# zero has. Count the outputs by closing the images of the unit vectors under addition.
m = 8; unit = [plain_transform([int(i == j) for i in range(8)], m) for j in range(8)]
for _ in range(200):
    x = [rng.randrange(m) for _ in range(8)]; y = [rng.randrange(m) for _ in range(8)]
    if plain_transform([(a + b) % m for a, b in zip(x, y)], m) != tuple((a + b) % m for a, b in zip(plain_transform(x, m), plain_transform(y, m))):
        fails.append("the wraparound transform is not additive")
reached = {(0,) * 8}; dq = deque(reached)
while dq:
    y = dq.popleft()
    for g in unit:
        z = tuple((a + b) % m for a, b in zip(y, g))
        if z not in reached: reached.add(z); dq.append(z)
if m ** 8 != len(reached) * 2 ** 12: fails.append("eight-point wraparound transform: not twelve bits")

# A comparator puts the smaller of two registers first. On distinct keys it sends at most two boards to
# one, so a network of c comparators sends at most 2^c orders to one, and a sorter needs 2^c >= n!.
def bitonic(n):
    net = []; size = 2
    while size <= n:
        net += [(start + i, start + size - 1 - i) for start in range(0, n, size) for i in range(size // 2)]
        half = size // 4
        while half:
            net += [(i, i + half) for i in range(n) if i % (2 * half) < half]
            half //= 2
        size *= 2
    return net

NINETEEN = [(0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7), (0, 1), (2, 3), (4, 5), (6, 7),
            (2, 4), (3, 5), (1, 4), (3, 6), (1, 2), (3, 4), (5, 6)]
FIVE = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]
for n, net, size in [(4, FIVE, 5), (4, bitonic(4), 6), (8, NINETEEN, 19), (8, bitonic(8), 24)]:
    boards = set(permutations(range(n))); merging = 0; bits = 0
    for i, j in net:
        piles = {}
        for b in boards:
            if b[i] > b[j]: c = list(b); c[i], c[j] = c[j], c[i]; b = tuple(c)
            piles[b] = piles.get(b, 0) + 1
        if max(piles.values()) > 2: fails.append(f"a comparator sent three boards to one n={n}")
        if len(piles) < len(boards): merging += 1
        boards = set(piles)
    if boards != {tuple(range(n))}: fails.append(f"a network does not sort n={n} size={size}")
    if len(net) != size or 2 ** merging < factorial(n): fails.append(f"comparator count n={n} size={size}")
if [(factorial(n) - 1).bit_length() for n in (3, 4, 5, 8, 12)] != [3, 5, 7, 16, 29]: fails.append("halvings to sort")

print("failures:", len(fails))
for f in fails[:20]: print("  ", f)
