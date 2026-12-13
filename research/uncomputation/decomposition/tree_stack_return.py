"""The tree return at heights 36 to 43: ../decomposition.md, section 5 (item T1, second play).

On the complete binary tree of height h with S = h + 2 slots, mu(h) = h - 4 for 36 <= h <= 66
(row T26).  This script builds a reach with h - 4 marks whose last board is one mark away from
empty, and replays it out and back.

  Out.  Clean L_(h-1), ..., L_6 from the top, one mark each (L_i in i + 3 slots), L_5 and L_4
        free (8 and 7 slots), the height-four foot s_4 for one mark (6 slots): (h - 6) + 1 marks so far,
        that is h - 5.  The h - 3 held roots leave 5 pennies for the right edge above
        the foot, a strip of N = h - 4 squares (square j is s_(4+j), its side input L_(3+j) held).
        Climb it with 5 pennies and ONE strip mark to a board X of at most 4 pennies holding N - 1:
        h - 4 = mu(h) marks.  Place the root, commit.
  Back. Wipe L_(h-1) (the one mark).  The board left, the roots L_(h-2), ..., L_4, the foot and the
        strip board X, is reachable from empty with no mark in h + 2 slots: free cleans of L_(h-2)
        down to L_4 (L_i in i + 4 slots, the h - 2 - i roots above it held), a free clean of the
        foot in 7, and a free play of the strip to X with 6 pennies.  Play that backward.

The strip parts come from strip_return.cpp (0-1 search; it finds a usable X exactly for
N <= 39, i.e. h <= 43).  This script does not trust them: it replays every strip move on the
tree's right edge with the tree's rule (s_k needs s_(k-1) and L_(k-1)).  The side cleans are
macro moves: a macro "clean subtree r of height j in `room` slots with k marks" is legal when the
pennies held outside the subtree plus `room` is at most S, and it adds the lone root r; its
backward form removes the lone root under the same room condition.  The facts behind the macros
are the clean rooms cited in section 5 (one-mark clean of height j in j + 3 slots, free clean in
j + 4, for 6 <= j <= 133; height 4: free in 7, one mark in 6; height 5: free in 8).  For heights
j <= JMAX (default 12) the script also builds each macro's sub-play from the rules with
tree_return.py and replays it on a lone height-j tree, checking room, marks and the end board.
As a check of the macro model, the same play family at heights 8 to 12 (where the climb is short
enough to need no edge mark, so the play out costs h - 5 = mu(h) there) is
expanded into single moves and replayed on the whole tree with tree_return.Board.

  python3 tree_stack_return.py            # heights 36 to 43, and the check that N = 40 has no X (15 s)
  python3 tree_stack_return.py 36 43 12   # lo, hi, JMAX
"""
import os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
if __package__:
    from . import tree_return as tr
else:
    import tree_return as tr

# cited clean rooms (section 5): (height, marks) -> room
def clean_room(j, marks):
    if j == 4:
        return {0: 7, 1: 6}[marks]
    if j == 5:
        return {0: 8}[marks]
    assert 6 <= j <= 133
    return {0: j + 4, 1: j + 3}[marks]


def check_macros(jmax):
    """build every macro sub-play of height <= jmax from the rules and replay it on its own tree"""
    ok = True
    for j in range(4, jmax + 1):
        cases = [(0, tr.rel_clean(j, clean_room(j, 0)))]
        if j == 4 or j >= 6:
            cases.append((1, tr.one_mark_clean(j, clean_room(j, 1))))
        for k, play in cases:
            b = tr.Board(j, clean_room(j, k))
            b.run(play)
            good = b.held == {1} and b.marks == k and b.peak <= clean_room(j, k)
            ok &= good
            print(f'  macro: height {j}, {k} mark(s), {clean_room(j, k)} slots: '
                  f'{b.ticks} ticks, {b.marks} marks, peak {b.peak}, ends on the lone root {b.held == {1}}; ok {good}')
    return ok


class Macro:
    """board of lone side roots L_i, the foot s_4 and the edge nodes s_5 .. s_h"""
    def __init__(self, h):
        self.h, self.S = h, h + 2
        self.held = set(); self.marks = 0; self.peak = 0

    def _room(self, room):
        if len(self.held) + room > self.S:
            raise ValueError(f'room: {len(self.held)} held + {room} > {self.S}')

    def clean(self, r, j, k):          # clean the height-j subtree r with k marks, keep its root
        assert r not in self.held
        self._room(clean_room(j, k)); self.held.add(r); self.marks += k
        self.peak = max(self.peak, len(self.held) - 1 + clean_room(j, k))

    def unclean(self, r, j):           # a free clean of r played backward
        assert r in self.held
        self.held.remove(r); self._room(clean_room(j, 0))
        self.peak = max(self.peak, len(self.held) + clean_room(j, 0))

    def wipe(self, r):                 # a lone side root whose children are not held: a mark
        assert r in self.held
        self.held.remove(r); self.marks += 1

    def edge(self, k):                 # toggle s_k, k >= 5, by the tree's rule
        v = ('s', k)
        kids = ('s', k - 1) in self.held and ('L', k - 1) in self.held
        if v in self.held:
            self.held.remove(v); self.marks += 0 if kids else 1
        else:
            if not kids:
                raise ValueError(f'placement of s_{k} without its children')
            if len(self.held) >= self.S:
                raise ValueError(f'no free slot for s_{k}')
            self.held.add(v)
        self.peak = max(self.peak, len(self.held))


def strip_plays(exe, N):
    result = subprocess.run([exe, '5', str(N)], capture_output=True, text=True)
    if result.returncode == 1 and result.stdout == 'none\n' and not result.stderr:
        return None
    result.check_returncode()
    out = result.stdout.splitlines()
    if len(out) != 3 or out[0] != 'ok' or result.stderr:
        raise ValueError('Invalid strip search response')
    climb = [int(x) for x in out[1].split()]
    build = [int(x) for x in out[2].split()]
    if not climb or climb[-1] != N or not build or any(
        not 1 <= x < N for x in climb[:-1] + build
    ):
        raise ValueError('Invalid strip search path')
    return climb, build


def run(h, exe):
    N = h - 4
    plays = strip_plays(exe, N)
    if plays is None:
        print(f'h={h}: no usable strip board for N = {N}')
        return False
    climb, build = plays
    assert climb[-1] == N
    b = Macro(h)
    for i in range(h - 1, 3, -1):                      # out: the side stack
        b.clean(('L', i), i, 1 if i >= 6 else 0)
    b.clean(('s', 4), 4, 1)                            # the foot
    side_marks = b.marks
    for j in climb:                                     # the climb, last move places the root
        b.edge(4 + j)
    m_out = b.marks
    root = ('s', h) in b.held
    b.held.remove(('s', h))                             # commit (move form): free, s_(h-1), L_(h-1) held
    assert ('s', h - 1) in b.held and ('L', h - 1) in b.held
    m0 = b.marks
    b.wipe(('L', h - 1))                                # back: the one mark
    for j in reversed(build):                           # the strip's free build to X, backward
        b.edge(4 + j)
    edge_left = any(v[0] == 's' and v[1] >= 5 for v in b.held)
    b.unclean(('s', 4), 4)
    for i in range(4, h - 1):
        b.unclean(('L', i), i)
    m_back = b.marks - m0
    ok = (root and not b.held and not edge_left and b.peak <= h + 2
          and m_out == h - 4 and m_back == 1 and side_marks == h - 5)
    print(f'h={h} S={h + 2}: out {m_out} marks ({side_marks} side and foot, {m_out - side_marks} on the edge; '
          f'climb {len(climb)} moves), root held {root}; back {m_back} mark (free build of X: {len(build)} moves); '
          f'peak {b.peak}; board empty {not b.held}; ok {ok}')
    return ok


def run_full(h, exe):
    """the same play with every macro expanded, replayed move by move on the whole tree (small h)"""
    plays = strip_plays(exe, h - 4)
    if plays is None:
        print(f'h={h}: no usable strip board'); return False
    climb, build = plays
    spine = {j: (1 << (h - j + 1)) - 1 for j in range(0, h + 1)}
    L = {i: 2 * spine[i + 1] for i in range(0, h)}
    out = []
    for i in range(h - 1, 3, -1):
        out += tr.shift(tr.one_mark_clean(i, i + 3) if i >= 6 else tr.rel_clean(i, clean_room(i, 0)), L[i])
    out += tr.shift(tr.one_mark_clean(4, 6), spine[4])
    out += [spine[4 + j] for j in climb]
    back = [1, L[h - 1]] + [spine[4 + j] for j in reversed(build)]
    back += tr.shift(tr.rel_clean(4, 7), spine[4])[::-1]
    for i in range(4, h - 1):
        back += tr.shift(tr.rel_clean(i, clean_room(i, 0)), L[i])[::-1]
    b = tr.Board(h, h + 2)
    b.run(out)
    root = 1 in b.held
    m_out = b.marks
    b.run(back)
    m_back = b.marks - m_out
    edge = m_out - (h - 5)
    ok = root and not b.held and b.peak <= h + 2 and m_back == 1 and edge <= 1
    print(f'  whole tree h={h} S={h + 2}: out {m_out} marks ({edge} on the edge), root held {root}; '
          f'back {m_back} mark; peak {b.peak}; board empty {not b.held}; {b.ticks} ticks; ok {ok}')
    return ok


def main(lo, hi, jmax):
    with tempfile.TemporaryDirectory() as directory:
        return check_in(directory, lo, hi, jmax)


def check_in(d, lo, hi, jmax):
    exe = os.path.join(d, 'strip_return')
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(here, 'strip_return.cpp')], check=True)
    ok = check_macros(jmax)
    print('the same play family replayed move by move on the whole tree at small heights')
    for h in range(8, 13):
        ok &= run_full(h, exe)
    for h in range(lo, hi + 1):
        ok &= run(h, exe)
    # the family stops at h = 43: no usable X at N = 40
    none40 = strip_plays(exe, 40) is None
    print('N = 40 (h = 44): no usable strip board:', none40)
    ok &= none40
    print('all ok' if ok else 'FAILURES')
    return ok


if __name__ == '__main__':
    a = sys.argv[1:]
    lo = int(a[0]) if a else 36
    hi = int(a[1]) if len(a) > 1 else 43
    jmax = int(a[2]) if len(a) > 2 else 12
    sys.exit(0 if main(lo, hi, jmax) else 1)
