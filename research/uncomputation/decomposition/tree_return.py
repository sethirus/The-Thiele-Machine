"""Move-level check of the tree return play in ../decomposition.md, section 5 (item T1).

On the complete binary tree of height h with S = h + 2 slots, build the book's
reach play with h - 5 marks (row T26; the construction in the appendix of
../../papers/room_time_erasure.tex): clean the left children L_i of the right
edge from the top down (one mark each for height i >= 6 in i + 3 slots, free
for heights 5 and 4 in 8 and 7 slots), clean the height-four foot for one mark
in six slots, and climb the right edge above the foot with the five spare
pennies.  Copy the root.  Then the return with ONE mark: play the climb
backward (free), wipe the topmost left root L_(h-1) (the mark), and undo the
foot and the remaining left roots from the bottom up, each by playing a free
clean of its subtree backward: the foot in 7 slots, L_i in i + 4 slots.

Every move is replayed on the tree by a checker that knows only the rules: a
leaf is placed or lifted freely, an inner node is placed or lifted freely
while both children are held, a held inner node lifted with a child missing
costs one mark, and a placement needs a free slot.  The checker reports the
peak, the marks out and back, and that the board ends empty.

All sub-plays are built from rules alone: free cleans and free reaches of
height-3 subtrees by breadth-first search, larger ones by the book's
recursions (clean = clean left, reach right in two fewer slots, root, reach
right backward, clean left backward; reach = clean the left children down a
right edge, a foot, and a climb on the edge).

The same check with a height-five foot (the play used at heights 67 and 68):
clean L_(h-1) .. L_6 for one mark each and L_5 free, clean the foot in the 7
slots left with three marks, climb with six pennies; back: climb backward,
wipe L_(h-1), the foot backward in 8 slots, L_i backward in i + 4.  The
three-mark foot is a free clean of the left half in 7 slots, then an
out-and-back loop of the right half in 6 slots through a board of at most 5
pennies holding its root (2 marks, found by a 0-1 breadth-first search on the
height-four tree), the root at the loop's midpoint, and a paid lift of the
left root.  At small heights this play is not the cheapest reach (it costs
h - 3 marks), so the check there is of the way back: one mark.

  python3 tree_return.py 6 14          # height-four foot, heights 6 to 14; seconds
  python3 tree_return.py 7 12 foot5    # height-five foot; about half a minute
"""
import sys
from collections import deque


def node(r, x):
    """actual node of relative heap index x in the subtree rooted at r"""
    d = x.bit_length() - 1
    return (r << d) + (x - (1 << d))


def bfs_play(k, room, goal):
    """free plays on a height-k tree (relative heap numbering), shortest to goal"""
    N = (1 << (k + 1)) - 1
    leaf0 = 1 << k
    start = 0
    prev = {start: None}
    dq = deque([start])
    while dq:
        b = dq.popleft()
        if goal(b):
            path = []
            while prev[b] is not None:
                b0, v = prev[b]
                path.append(v); b = b0
            return path[::-1]
        cnt = bin(b).count('1')
        for v in range(1, N + 1):
            bit = 1 << v
            ok = v >= leaf0 or ((b >> (2 * v)) & 1 and (b >> (2 * v + 1)) & 1)
            if not ok:
                continue
            if b & bit:
                nb = b ^ bit
            elif cnt < room:
                nb = b | bit
            else:
                continue
            if nb not in prev:
                prev[nb] = (b, v); dq.append(nb)
    return None


_cache = {}


def rel_clean(k, room):
    key = ('c', k, room)
    if key not in _cache:
        _cache[key] = _build_clean(k, room)
    return _cache[key]


def rel_reach(k, room, cap):
    key = ('r', k, room, cap)
    if key not in _cache:
        _cache[key] = _build_reach(k, room, cap)
    return _cache[key]


def shift(play, x):
    """relative play of a subtree placed at relative node x"""
    return [node(x, v) for v in play]


def _build_clean(k, room):
    if k <= 3:
        return bfs_play(k, room, lambda b: b == 2)
    a = rel_clean(k - 1, room)
    b = rel_reach(k - 1, room - 2, room - 2)
    c = rel_clean(k - 1, room - 1)
    if a is None or b is None or c is None:
        return None
    B = shift(b, 3)
    return shift(a, 2) + B + [1] + B[::-1] + shift(c, 2)[::-1]


def strip_clean(n, p):
    """free play on a strip 1..n (square 0 glued) leaving n alone, n <= 2^(p-1)"""
    if n == 0:
        return []
    if p < 1 or n > 2 ** (p - 1):
        return None
    if n == 1:
        return [1]
    n1 = (n + 1) // 2
    A = strip_clean(n1, p - 1)
    Bp = strip_clean(n - n1, p - 1)
    if A is None or Bp is None:
        return None
    return A + [x + n1 for x in Bp] + A[::-1]


def strip_reach(n, p):
    if n == 0 or (p >= 1 and n <= 2 ** (p - 1)):
        return strip_clean(n, p)
    if p < 1 or n > 2 ** p - 1:
        return None
    m = 2 ** (p - 1)
    A = strip_clean(m, p)
    Bp = strip_reach(n - m, p - 1)
    if A is None or Bp is None:
        return None
    return A + [x + m for x in Bp]


def strip_end(play):
    held = set()
    for x in play:
        held ^= {x}
    return len(held)


def _build_reach(k, room, cap):
    if k <= 3:
        return bfs_play(k, room, lambda b: (b >> 1) & 1 and bin(b).count('1') <= cap)
    # right edge: relative spine node at height j is 2^(k-j+1) - 1; its left child 2*(that)
    for f in range(k - 1, -1, -1):
        play = []
        held = 0
        ok = True
        for i in range(k - 1, f - 1, -1):
            s_up = (1 << (k - i)) - 1          # spine node at height i + 1
            sub = rel_clean(i, room - held)
            if sub is None:
                ok = False; break
            play += shift(sub, 2 * s_up); held += 1
        if not ok:
            continue
        foot = (1 << (k - f + 1)) - 1
        sub = rel_clean(f, room - held)
        if sub is None:
            continue
        play += shift(sub, foot); held += 1
        p = room - held
        st = strip_reach(k - f, p)
        if st is None or held + strip_end(st) > cap:
            continue
        play += [(1 << (k - f - j + 1)) - 1 for j in st]   # strip square j = spine node at height f + j
        return play
    return None


def one_mark_clean(k, room):
    a = rel_clean(k - 1, room)
    b = rel_reach(k - 1, room - 1, room - 2)
    if a is None or b is None:
        return None
    B = shift(b, 3)
    return shift(a, 2) + B + [1, 2] + B[::-1]


class Board:
    def __init__(self, h, S):
        self.h, self.S = h, S
        self.leaf0 = 1 << h
        self.held = set()
        self.marks = 0
        self.peak = 0
        self.ticks = 0

    def move(self, v):
        kids = v >= self.leaf0 or (2 * v in self.held and 2 * v + 1 in self.held)
        if v in self.held:
            self.held.remove(v)
            if not kids:
                self.marks += 1
        else:
            if not kids:
                raise ValueError(f'placement of {v} without its children')
            if len(self.held) >= self.S:
                raise ValueError(f'no free slot for {v}')
            self.held.add(v)
        self.peak = max(self.peak, len(self.held))
        self.ticks += 1

    def run(self, play):
        for v in play:
            self.move(v)


def marked_loop(k, room, cap):
    """least-mark out-and-back play on a height-k tree in `room` slots through a
    board holding the root with at most `cap` pennies (0-1 BFS); returns
    (play, index of the turning point)"""
    N = (1 << (k + 1)) - 1
    leaf0 = 1 << k
    start = (0, 0)
    dist = {start: 0}
    par = {start: None}
    dq = deque([start])
    goal = None
    while dq:
        st = dq.popleft()
        b, ph = st
        d = dist[st]
        if ph == 1 and b == 0:
            goal = st; break
        cnt = bin(b).count('1')
        nxt = []
        if ph == 0 and (b >> 1) & 1 and cnt <= cap:
            nxt.append(((b, 1), 0, None))
        for v in range(1, N + 1):
            bit = 1 << v
            kids = v >= leaf0 or ((b >> (2 * v)) & 1 and (b >> (2 * v + 1)) & 1)
            if b & bit:
                nxt.append(((b ^ bit, ph), 0 if kids else 1, v))
            elif kids and cnt < room:
                nxt.append(((b | bit, ph), 0, v))
        for ns, w, mv in nxt:
            if ns not in dist or dist[ns] > d + w:
                dist[ns] = d + w; par[ns] = (st, mv)
                if w:
                    dq.append(ns)
                else:
                    dq.appendleft(ns)
    path = []
    s = goal
    while par[s] is not None:
        s0, mv = par[s]; path.append(mv); s = s0
    path = path[::-1]
    t = path.index(None)
    return path[:t] + path[t + 1:], t


def three_mark_foot5():
    """clean of a height-five tree in 7 slots with three marks"""
    if 'loop' not in _cache:
        _cache['loop'] = marked_loop(4, 6, 5)
    loop, t = _cache['loop']
    Lp = shift(loop, 3)
    return shift(rel_clean(4, 7), 2) + Lp[:t] + [1, 2] + Lp[t:]


def closed_walk(h, f=4):
    S = h + 2
    spine = {j: (1 << (h - j + 1)) - 1 for j in range(0, h + 1)}   # spine[h] = 1, the root
    L = {i: 2 * spine[i + 1] for i in range(0, h)}                   # left child of spine[i + 1]
    out = []
    for i in range(h - 1, f - 1, -1):
        room = i + 3
        sub = one_mark_clean(i, room) if i >= 6 else rel_clean(i, room)
        out += shift(sub, L[i])
    if f == 4:
        out += shift(one_mark_clean(4, 6), spine[4])
        p = 5
    else:
        out += shift(three_mark_foot5(), spine[5])
        p = 6
    st = strip_reach(h - f, p)
    climb = [spine[f + j] for j in st]
    out += climb
    back = climb[::-1] + [L[h - 1]]
    back += shift(rel_clean(f, f + 3), spine[f])[::-1]
    for i in range(f, h - 1):
        back += shift(rel_clean(i, i + 4), L[i])[::-1]
    return S, out, back


def main(lo, hi, f):
    fails = 0
    for h in range(lo, hi + 1):
        S, out, back = closed_walk(h, f)
        b = Board(h, S)
        b.run(out)
        root_held = 1 in b.held
        m_out, t_out = b.marks, b.ticks
        b.run(back)
        m_back = b.marks - m_out
        want_out = h - 5 if f == 4 else h - 3
        ok = root_held and not b.held and b.peak <= S and m_out == want_out and m_back == 1
        fails += not ok
        print(f'h={h} S={S} foot height {f}: out {t_out} ticks, {m_out} marks, root held {root_held}; '
              f'back {b.ticks - t_out} ticks, {m_back} mark; peak {b.peak}; '
              f'board empty {not b.held}; ok {ok}')
    print('failures:', fails)
    return fails


if __name__ == '__main__':
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    f = 5 if len(sys.argv) > 3 and sys.argv[3] == 'foot5' else 4
    sys.exit(1 if main(lo, hi, f) else 0)
