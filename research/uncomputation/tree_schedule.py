"""Clean uncomputation schedules for tree-shaped oracles, generated rather than searched.

A tree-shaped oracle computes each internal node from its two children with an
irreversible gate (an AND, an OR, or a k-bit compression function) and copies the
root out.  Every node value needs scratch, and the scratch must be returned to
zero.  With fewer scratch slots than nodes, some values have to be uncomputed and
recomputed: this is the reversible pebble game on a complete binary tree.

A move toggles one node: place it in a free slot, or clear it from its slot.
Either needs both children held (a leaf needs only the inputs).  A clean play
starts empty and ends holding the root alone, with at most S slots in use at any
time.  The circuit is then: the play, copy the root, the play backwards.

For an oracle the forward play need only reach the root: `oracle_play(h, S)`
works from the least reach stock h - 1 + d(h + 1) upward, and the circuit is the
play, a copy of the root, and the play backwards.  The clean generators below
(ending with the root alone) are the objective of the paper and are used inside it.

Clean generators:

* `clnv(h)`: the Chan-Lauria-Nordstrom-Vinyals play at the least possible stock
  h + d(h) (Kralovic; Chan et al.), in t(h) moves, where t is the recurrence in
  room_time_erasure.tex, "Clean time at minimum unmarked space".

* `plan(h, S)`: for any budget S >= h + d(h), the shortest play in a family that
  contains the CLNV play and Bennett's compute-everything play.  It is a dynamic
  program over the right spine: hold the left branches (each cleaned to its root,
  or computed in full), place a foot, and climb the spine, either directly by the
  optimal chain recursion (Knill) or by splitting the climb at a spine node.  The
  tables have polynomially many entries in h and S; the play is emitted node by node.

Every play is replayed move by move (`replay`) before it is used.  The family is
not exhaustive: exact search finds shorter plays for small trees, and
`python tree_schedule.py --optimal` prints the comparison.

Nodes are numbered heap-style: the root is 1, the children of v are 2v and 2v+1,
and the leaves of a height-h tree are 2^h .. 2^(h+1)-1.
"""

from __future__ import annotations

import argparse
import sys
from collections import deque
from functools import lru_cache

sys.setrecursionlimit(1 << 16)
INF = float("inf")


# ---------------------------------------------------------------- least stock

def g(d: int) -> int:
    v = 0
    for i in range(2, d + 1):
        v = v + 2 ** (v + i - 2)
    return v


def d_of(h: int) -> int:
    d = 1
    while h > g(d):
        d += 1
    return d


def stock(h: int) -> int:
    """The least clean stock of a complete binary tree of height h, with no resets."""
    return h + d_of(h)


def reach_stock(h: int) -> int:
    """The least slots in which a play with no resets can hold the root at all,
    h - 1 + d(h + 1) (Kralovic; Chan et al.)."""
    return h - 1 + d_of(h + 1)


def size(h: int) -> int:
    return 2 ** (h + 1) - 1


# ------------------------------------------------------------- the CLNV play

@lru_cache(maxsize=None)
def t(h: int) -> int:
    if h == 0:
        return 1
    k = g(d_of(h) - 1)
    return 2 * sum(t(j) for j in range(k, h)) + 2 * t(k) + s(h - k)


@lru_cache(maxsize=None)
def s(m: int) -> int:
    if m == 1:
        return 1
    p = 2 ** ((m - 1).bit_length() - 1)
    return 2 * s(p) + s(m - p)


def spine(v: int, h: int) -> list[int]:
    """spine[j] is the node at height j on the right spine of the subtree at v."""
    nodes = [v]
    for _ in range(h):
        nodes.append(2 * nodes[-1] + 1)
    return nodes[::-1]


def midpoint_climb(nodes: list[int]) -> list[int]:
    m = len(nodes)
    if m == 1:
        return [nodes[0]]
    p = 2 ** ((m - 1).bit_length() - 1)
    first = midpoint_climb(nodes[:p])
    return first + midpoint_climb(nodes[p:]) + first[::-1]


def clnv(h: int, v: int = 1) -> list[int]:
    if h == 0:
        return [v]
    k = g(d_of(h) - 1)
    sp = spine(v, h)
    lefts = [(2 * sp[j + 1], j) for j in range(h - 1, k - 1, -1)]
    play: list[int] = []
    for node, height in lefts:
        play += clnv(height, node)
    foot = clnv(k, sp[k])
    play += foot + midpoint_climb(sp[k + 1:h + 1]) + foot[::-1]
    for node, height in reversed(lefts):
        play += clnv(height, node)[::-1]
    return play


# ------------------------------------------------------------ budgeted plans

@lru_cache(maxsize=None)
def chain(m: int, p: int) -> tuple[float, int]:
    """Least moves to hold only the top of an m-node chain above a held base,
    with p slots (the top included), and the best first split."""
    if m == 0:
        return 0, 0
    if p <= 0:
        return INF, 0
    if m == 1:
        return 1, 0
    best, arg = INF, 0
    for j in range(1, m):
        c = chain(j, p)[0] + chain(m - j, p - 1)[0] + chain(j, p - 1)[0]
        if c < best:
            best, arg = c, j
    return best, arg


@lru_cache(maxsize=None)
def sides(lo: int, hi: int, slots: int) -> dict:
    """Left branches at heights hi-1 down to lo, built in that order and held.
    Each is cleaned to its root (one slot) or computed in full.  For each number
    of slots held at the end: the least build-plus-unbuild cost and the modes.
    A branch is unbuilt while the subtree root is up, so it gets one slot less
    than is free when it is built, and uses the same play both ways."""
    states: dict = {0: (0, ())}
    for j in range(hi - 1, lo - 1, -1):
        new: dict = {}
        for held, (cost, modes) in states.items():
            room = slots - held - 1
            options = [(1, 2 * clean(j, room)[0], ("clean", room))]
            if size(j) <= room:
                options.append((size(j), 2 * size(j), ("full",)))
            for extra, c, mode in options:
                if c < INF and cost + c < new.get(held + extra, (INF,))[0]:
                    new[held + extra] = (cost + c, modes + (mode,))
        states = new
    return states


@lru_cache(maxsize=None)
def climb(a: int, b: int, slots: int) -> tuple:
    """The spine node at height a is held outside the budget.  Place the spine node
    at height b and end holding only it; the left branches it needs are built and
    removed inside."""
    if slots < 1:
        return INF, ()
    best: tuple = (INF, ())
    for held, (cost, modes) in sides(a, b, slots).items():
        c = chain(b - a, slots - held)[0]
        if cost + c < best[0]:
            best = (cost + c, ("direct", held, modes))
    for c in range(a + 1, b):
        x = climb(a, c, slots)[0] + climb(c, b, slots - 1)[0] + climb(a, c, slots - 1)[0]
        if x < best[0]:
            best = (x, ("split", c))
    return best


@lru_cache(maxsize=None)
def clean(h: int, slots: int) -> tuple:
    """Least moves in the family to go from empty to the subtree root alone."""
    if slots < 1:
        return INF, ()
    if h == 0:
        return 1, ("leaf",)
    best: tuple = (INF, ())
    for k in range(h):
        # left branches first, then the foot, then a direct climb (the CLNV shape)
        for held, (cost, modes) in sides(k, h, slots).items():
            room = slots - held - 1
            feet = [(1, 2 * clean(k, room)[0], ("clean", room))]
            if size(k) <= room:
                feet.append((size(k), 2 * size(k), ("full",)))
            for extra, fc, fmode in feet:
                c = chain(h - k, slots - held - extra)[0]
                if cost + fc + c < best[0]:
                    best = (cost + fc + c, ("lefts", k, held, modes, fmode))
        # the foot first, then a climb that builds its own left branches
        x = clean(k, slots)[0] + climb(k, h, slots - 1)[0] + clean(k, slots - 1)[0]
        if x < best[0]:
            best = (x, ("foot", k))
        if size(k) <= slots - 1:
            x = 2 * size(k) + climb(k, h, slots - size(k))[0]
            if x < best[0]:
                best = (x, ("footfull", k))
    return best


# For an oracle the forward play need only reach the root: copy it out and run the
# same moves backwards.  Nothing in a reach is taken down again, so a branch built
# on the way gets all the room that is free when it is built.

@lru_cache(maxsize=None)
def chain_reach(m: int, p: int) -> tuple:
    """Least moves to hold the top of an m-node chain above a held base, anything
    else allowed, with p slots; and the best split."""
    if m == 0:
        return 0, 0
    if p <= 0:
        return INF, 0
    if m == 1:
        return 1, 0
    best, arg = INF, 0
    for j in range(1, m):
        c = chain(j, p)[0] + chain_reach(m - j, p - 1)[0]
        if c < best:
            best, arg = c, j
    return best, arg


@lru_cache(maxsize=None)
def sides_reach(lo: int, hi: int, slots: int) -> dict:
    """Like `sides`, but the branches are only built: one direction, full room."""
    states: dict = {0: (0, ())}
    for j in range(hi - 1, lo - 1, -1):
        new: dict = {}
        for held, (cost, modes) in states.items():
            room = slots - held
            options = [(1, clean(j, room)[0], ("clean", room))]
            if size(j) <= room:
                options.append((size(j), size(j), ("full",)))
            for extra, c, mode in options:
                if c < INF and cost + c < new.get(held + extra, (INF,))[0]:
                    new[held + extra] = (cost + c, modes + (mode,))
        states = new
    return states


@lru_cache(maxsize=None)
def climb_reach(a: int, b: int, slots: int) -> tuple:
    if slots < 1:
        return INF, ()
    best: tuple = (INF, ())
    for held, (cost, modes) in sides_reach(a, b, slots).items():
        c = chain_reach(b - a, slots - held)[0]
        if cost + c < best[0]:
            best = (cost + c, ("direct", held, modes))
    for c in range(a + 1, b):
        x = climb(a, c, slots)[0] + climb_reach(c, b, slots - 1)[0]
        if x < best[0]:
            best = (x, ("split", c))
    return best


@lru_cache(maxsize=None)
def reach(h: int, slots: int) -> tuple:
    """Least moves in the family to go from empty to any board holding the root."""
    if slots < 1:
        return INF, ()
    if h == 0:
        return 1, ("leaf",)
    best: tuple = (INF, ())
    for k in range(h):
        for held, (cost, modes) in sides_reach(k, h, slots).items():
            room = slots - held
            feet = [(1, clean(k, room)[0], ("clean", room))]
            if size(k) <= room:
                feet.append((size(k), size(k), ("full",)))
            for extra, fc, fmode in feet:
                c = chain_reach(h - k, slots - held - extra)[0]
                if cost + fc + c < best[0]:
                    best = (cost + fc + c, ("lefts", k, held, modes, fmode))
        x = clean(k, slots)[0] + climb_reach(k, h, slots - 1)[0]
        if x < best[0]:
            best = (x, ("foot", k))
        if size(k) <= slots - 1:
            x = size(k) + climb_reach(k, h, slots - size(k))[0]
            if x < best[0]:
                best = (x, ("footfull", k))
    return best


def full_play(v: int, h: int) -> list[int]:
    if h == 0:
        return [v]
    return full_play(2 * v, h - 1) + full_play(2 * v + 1, h - 1) + [v]


def chain_play(nodes: list[int], p: int) -> list[int]:
    m = len(nodes)
    if m == 0:
        return []
    if m == 1:
        return [nodes[0]]
    j = chain(m, p)[1]
    return (chain_play(nodes[:j], p) + chain_play(nodes[j:], p - 1)
            + chain_play(nodes[:j], p - 1)[::-1])


def branch_play(v: int, h: int, mode: tuple) -> list[int]:
    return clean_play(v, h, mode[1]) if mode[0] == "clean" else full_play(v, h)


def climb_play(sp: list[int], a: int, b: int, slots: int) -> list[int]:
    cost, how = climb(a, b, slots)
    if cost == INF:
        raise ValueError("no climb in this budget")
    if how[0] == "split":
        c = how[1]
        return (climb_play(sp, a, c, slots) + climb_play(sp, c, b, slots - 1)
                + climb_play(sp, a, c, slots - 1)[::-1])
    _, held, modes = how
    built = [branch_play(2 * sp[j + 1], j, mode)
             for j, mode in zip(range(b - 1, a - 1, -1), modes)]
    play = [x for part in built for x in part]
    play += chain_play(sp[a + 1:b + 1], slots - held)
    for part in reversed(built):
        play += part[::-1]
    return play


def clean_play(v: int, h: int, slots: int) -> list[int]:
    cost, how = clean(h, slots)
    if cost == INF:
        raise ValueError(f"height {h} cannot be cleaned in {slots} slots")
    if how[0] == "leaf":
        return [v]
    sp = spine(v, h)
    if how[0] == "lefts":
        _, k, held, modes, fmode = how
        built = [branch_play(2 * sp[j + 1], j, mode)
                 for j, mode in zip(range(h - 1, k - 1, -1), modes)]
        foot = branch_play(sp[k], k, fmode)
        extra = 1 if fmode[0] == "clean" else size(k)
        play = [x for part in built for x in part] + foot
        play += chain_play(sp[k + 1:h + 1], slots - held - extra) + foot[::-1]
        for part in reversed(built):
            play += part[::-1]
        return play
    k = how[1]
    if how[0] == "foot":
        return (clean_play(sp[k], k, slots) + climb_play(sp, k, h, slots - 1)
                + clean_play(sp[k], k, slots - 1)[::-1])
    foot = full_play(sp[k], k)
    return foot + climb_play(sp, k, h, slots - size(k)) + foot[::-1]


def chain_reach_play(nodes: list[int], p: int) -> list[int]:
    m = len(nodes)
    if m == 0:
        return []
    if m == 1:
        return [nodes[0]]
    j = chain_reach(m, p)[1]
    return chain_play(nodes[:j], p) + chain_reach_play(nodes[j:], p - 1)


def climb_reach_play(sp: list[int], a: int, b: int, slots: int) -> list[int]:
    cost, how = climb_reach(a, b, slots)
    if cost == INF:
        raise ValueError("no climb in this budget")
    if how[0] == "split":
        c = how[1]
        return climb_play(sp, a, c, slots) + climb_reach_play(sp, c, b, slots - 1)
    _, held, modes = how
    play = []
    for j, mode in zip(range(b - 1, a - 1, -1), modes):
        play += branch_play(2 * sp[j + 1], j, mode)
    return play + chain_reach_play(sp[a + 1:b + 1], slots - held)


def reach_play(v: int, h: int, slots: int) -> list[int]:
    cost, how = reach(h, slots)
    if cost == INF:
        raise ValueError(f"height {h} cannot reach its root in {slots} slots")
    if how[0] == "leaf":
        return [v]
    sp = spine(v, h)
    if how[0] == "lefts":
        _, k, held, modes, fmode = how
        play = []
        for j, mode in zip(range(h - 1, k - 1, -1), modes):
            play += branch_play(2 * sp[j + 1], j, mode)
        extra = 1 if fmode[0] == "clean" else size(k)
        play += branch_play(sp[k], k, fmode)
        return play + chain_reach_play(sp[k + 1:h + 1], slots - held - extra)
    k = how[1]
    if how[0] == "foot":
        return clean_play(sp[k], k, slots) + climb_reach_play(sp, k, h, slots - 1)
    return full_play(sp[k], k) + climb_reach_play(sp, k, h, slots - size(k))


def reach_moves(h: int, slots: int) -> int:
    """Length of `oracle_play(h, slots)` before the copy: the circuit has twice this
    many node gates plus one copy."""
    if slots >= size(h):
        return size(h)
    c = reach(h, slots)[0]
    if c == INF:
        raise ValueError(f"height {h} cannot reach its root in {slots} slots")
    return int(c)


def oracle_play(h: int, slots: int, polish: bool = False) -> list[int]:
    """A play from empty to a board holding the root, in the given slots, checked by
    replay.  The oracle is this play, a copy of the root, and the play backwards."""
    if slots >= size(h):
        play = full_play(1, h)
    else:
        play = reach_play(1, h, slots)
    if polish:
        play = improve(h, slots, play)
    n, peak, board = replay(h, play)
    if peak > slots or 1 not in board:
        raise AssertionError("generated play failed its replay")
    return play


def least_reach_slots(h: int) -> int:
    """Least slots at which the planner reaches the root."""
    S = 1
    while reach(h, S)[0] == INF and S < size(h):
        S += 1
    return S


def moves(h: int, slots: int) -> int:
    """Length of `plan(h, slots)`."""
    if slots >= size(h):
        return 2 * size(h) - 1
    c = clean(h, slots)[0]
    if c == INF:
        raise ValueError(f"height {h} needs at least {stock(h)} slots")
    return int(c)


def plan(h: int, slots: int) -> list[int]:
    """A clean play for height h in the given number of slots, checked by replay."""
    if slots >= size(h):
        play = full_play(1, h)
        play = play + [v for v in play[::-1] if v != 1]
    else:
        play = clean_play(1, h, slots)
    n, peak, board = replay(h, play)
    if peak > slots or board != {1} or n != moves(h, slots):
        raise AssertionError("generated play failed its replay")
    return play


# ------------------------------------------------------------------- checks

def replay(h: int, play: list[int]) -> tuple[int, int, set]:
    """Check every move; return (moves, peak slots, final board)."""
    first_leaf = 2 ** h
    board: set = set()
    peak = 0
    for i, v in enumerate(play):
        if not 1 <= v < 2 ** (h + 1):
            raise ValueError(f"move {i}: no node {v}")
        if v < first_leaf and not (2 * v in board and 2 * v + 1 in board):
            raise ValueError(f"move {i}: toggled {v} without both children")
        board ^= {v}
        peak = max(peak, len(board))
    return len(play), peak, board


def exact_moves(h: int, slots: int) -> int | None:
    """Least clean moves by breadth-first search over all boards (heights <= 3)."""
    n = size(h)
    need = [0] * (n + 1)
    for v in range(1, 2 ** h):
        need[v] = (1 << (2 * v - 1)) | (1 << (2 * v))
    dist = {0: 0}
    queue = deque([0])
    while queue:
        board = queue.popleft()
        if board == 1:
            return dist[board]
        full = bin(board).count("1") >= slots
        for v in range(1, n + 1):
            bit = 1 << (v - 1)
            if board & need[v] != need[v] or (full and not board & bit):
                continue
            nxt = board ^ bit
            if nxt not in dist:
                dist[nxt] = dist[board] + 1
                queue.append(nxt)
    return None


def improve(h: int, slots: int, play: list[int], window: int = 40, touched: int = 20) -> list[int]:
    """Shorten a clean play by exact search on windows.  For each stretch of the play
    that touches at most `touched` nodes, find a shortest legal path between its two
    end boards that moves only those nodes, and splice it in when it is shorter.
    The result is replayed; it is a local optimum, not a global one."""
    first_leaf = 2 ** h
    goal = replay(h, play)[2]

    def shortest(start: frozenset, end: frozenset, nodes: list[int], limit: int):
        index = {v: i for i, v in enumerate(nodes)}
        frozen = start - set(nodes)
        needs = []
        for v in nodes:
            mask, ok = 0, True
            if v < first_leaf:
                for c in (2 * v, 2 * v + 1):
                    if c in index:
                        mask |= 1 << index[c]
                    elif c not in frozen:
                        ok = False
            needs.append((mask, ok))
        code = lambda board: sum(1 << index[v] for v in board if v in index)
        a, b = code(start), code(end)
        back = {a: None}
        dist = {a: 0}
        queue = deque([a])
        while queue:
            x = queue.popleft()
            if x == b:
                break
            if dist[x] >= limit - 1:
                continue
            free = bin(x).count("1") + len(frozen) < slots
            for i, (mask, ok) in enumerate(needs):
                bit = 1 << i
                if ok and x & mask == mask and (free or x & bit):
                    y = x ^ bit
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        back[y] = (x, nodes[i])
                        queue.append(y)
        if b not in dist or dist[b] >= limit:
            return None
        path, y = [], b
        while back[y] is not None:
            y, v = back[y]
            path.append(v)
        return path[::-1]

    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(play):
            for width in (window, window // 2):
                j = min(len(play), i + width)
                nodes = sorted(set(play[i:j]))
                if len(nodes) > touched:
                    continue
                before = set()
                for v in play[:i]:
                    before ^= {v}
                after = set(before)
                for v in play[i:j]:
                    after ^= {v}
                better = shortest(frozenset(before), frozenset(after), nodes, j - i)
                if better is not None:
                    play = play[:i] + better + play[j:]
                    changed = True
                    break
            i += max(1, window // 4)
    n, peak, board = replay(h, play)
    if peak > slots or board != goal:
        raise AssertionError("improved play failed its replay")
    return play


# Least clean moves at height 4, from tree_penny_path.cpp (exhaustive up to mirror symmetry).
HEIGHT4_OPTIMA = {7: 155, 8: 115, 9: 105, 10: 103}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--height", type=int, default=8)
    ap.add_argument("--optimal", action="store_true", help="compare with exact optima")
    args = ap.parse_args()
    if args.optimal:
        print("height slots  CLNV  plan  optimum")
        rows = [(h, S, exact_moves(h, S)) for h in (2, 3) for S in range(stock(h), size(h))]
        rows += [(4, S, m) for S, m in HEIGHT4_OPTIMA.items()]
        for h, S, best in rows:
            c = t(h) if S == stock(h) else ""
            print(f"{h:6} {S:5} {c!s:>5} {moves(h, S):5} {best:8}")
    else:
        print("height  nodes  least-slots   CLNV  plan@least  plan@+1  plan@+2  plan@+4  Bennett")
        for h in range(1, args.height + 1):
            S = stock(h)
            play = clnv(h)
            assert len(play) == t(h) and replay(h, play)[1:] == (S, {1})
            row = [len(plan(h, S + e)) for e in (0, 1, 2, 4)]
            print(f"{h:6} {size(h):6} {S:12} {t(h):6} " + " ".join(f"{x:10}" for x in row)
                  + f"  {2 * size(h) - 1:7}")
