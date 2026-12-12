"""Chapter twenty-three: what a run computes is what it settles.

A machine is some places and some moves, each move sending every place to a
next one.  A question is any yes-or-no question about where the machine is,
so on n places there are 2**n of them.  Its answer is kept from a place when
every place a run can get to from there gives the same answer.

Every machine with one move on up to five places, and every machine with two
moves on up to four, is tried, with every question, against:

  kept never goes back;
  a run from x to y leaves something kept at y that was open at x exactly
    when no run leads from y back to x;
  everything kept at y was kept at x exactly when there is a way back;
  a record in the order 0, 1, 2 that no move lowers rises only where there is
    no way back, and each of its levels is a kept question once reached;
  the machine read through what is kept meets the definition's three lines
    exactly when the moves with no way back are priced and some run from the
    start has no way back, and at no price the one line that fails is the toll;
  with no two arrows meeting there is always a way back, and a move with no
    way back lands two places on one;
  where every move has a move that takes it back there is always a way back
    and nothing is settled, and a move to a place where the machine then
    stands still lands two places on one;
  with one rule, whoever looks late enough can rely on an answer exactly when
    it is kept from some tick on, and a run computes something exactly when
    its start never comes back.

Then the three definitions of what a machine computes, each tried on every
small machine: stopping with an answer showing, Turing's figures printed in
order, and a guess that changes only so many times.
"""
from itertools import product

fails = []


def note(msg):
    fails.append(msg)


def reach_sets(n, moves):
    """R[x] is the set of places a run can get to from x, as a bitmask."""
    R = [1 << x for x in range(n)]
    changed = True
    while changed:
        changed = False
        for x in range(n):
            r = R[x]
            for mv in moves:
                r |= R[mv[x]]
            if r != R[x]:
                R[x] = r
                changed = True
    return R


def kept(Q, Rx):
    """The answer to Q is the same at every place in Rx."""
    return (Q & Rx) in (0, Rx)


def check_machine(n, moves, full):
    R = reach_sets(n, moves)
    questions = range(1 << n)
    K = [[kept(Q, R[x]) for Q in questions] for x in range(n)]
    # kept never goes back
    for x in range(n):
        for mv in moves:
            y = mv[x]
            if any(K[x][Q] and not K[y][Q] for Q in questions):
                note('a kept answer was taken back')
    for x in range(n):
        for y in range(n):
            if not (R[x] >> y) & 1:
                continue
            back = bool((R[y] >> x) & 1)
            settles = any((not K[x][Q]) and K[y][Q] for Q in questions)
            if settles == back:
                note('settling and no way back disagree')
            grows = all(K[x][Q] for Q in questions if K[y][Q])
            if grows != back:
                note('what is kept and the way back disagree')
    one_to_one = [len(set(mv)) == n for mv in moves]
    if all(one_to_one):
        for x in range(n):
            for y in range(n):
                if (R[x] >> y) & 1 and not (R[y] >> x) & 1:
                    note('no two arrows meet and still no way back')
    for i, mv in enumerate(moves):
        for x in range(n):
            if not (R[mv[x]] >> x) & 1 and one_to_one[i]:
                note('a move with no way back that lands no two on one')
    # every move has a move that takes it back: then there is always a way back
    if all(any(other[mv[x]] == x for other in moves) for mv in moves for x in range(n)):
        for x in range(n):
            for y in range(n):
                if (R[x] >> y) & 1:
                    if not (R[y] >> x) & 1:
                        note('every move can be undone and still no way back')
                    if any((not K[x][Q]) and K[y][Q] for Q in questions):
                        note('every move can be undone and something was settled')
    # a move to a place where the machine then stands still lands two places on one
    for mv in moves:
        for x in range(n):
            if mv[x] != x and mv[mv[x]] == mv[x] and len(set(mv)) == n:
                note('stopped and stayed with no two landing on one')
    if not full:
        return
    # a record in the order 0, 1, 2 that no move lowers
    for r in product(range(3), repeat=n):
        if any(r[x] > r[mv[x]] for mv in moves for x in range(n)):
            continue
        for x in range(n):
            for y in range(n):
                if (R[x] >> y) & 1 and r[y] > r[x] and (R[y] >> x) & 1:
                    note('a record rose where there was a way back')
            for a in range(3):
                if r[x] >= a:
                    level = sum(1 << z for z in range(n) if r[z] >= a)
                    if not K[x][level]:
                        note('a level reached was not kept')
    # the three lines, read through what is kept
    below = [[all(K[y][Q] for Q in questions if K[x][Q]) for y in range(n)] for x in range(n)]
    one_way = [[not (R[mv[x]] >> x) & 1 for x in range(n)] for mv in moves]
    for price in product(range(2), repeat=len(moves)):
        for s in range(n):
            toll = all(price[i] >= 1 for i, mv in enumerate(moves)
                       for x in range(n) if not below[mv[x]][x])
            never_lowers = all(below[x][mv[x]] for mv in moves for x in range(n))
            raised = any((R[s] >> y) & 1 and not below[y][s] for y in range(n))
            thiele = toll and never_lowers and raised
            priced = all(price[i] >= 1 for i in range(len(moves)) if any(one_way[i]))
            leaves = any((R[s] >> y) & 1 and not (R[y] >> s) & 1 for y in range(n))
            if thiele != (priced and leaves):
                note('the three lines and the count disagree')
            if not never_lowers:
                note('what is kept was lowered')
            if not any(price) and raised and toll:
                note('at no price the toll still held')


def check_one_rule(n, f):
    R = reach_sets(n, [f])
    horizon = 3 * n + 2
    for s in range(n):
        run = [s]
        for _ in range(horizon):
            run.append(f[run[-1]])
        comes_back = s in run[1:n + 1]
        computes = False
        for Q in range(1 << n):
            look = [(Q >> x) & 1 for x in run]
            # from some tick on every look agrees: the run repeats within n ticks, so
            # agreement over two more rounds is agreement for good
            relied = any(all(look[t] == look[T] for t in range(T, T + 2 * n + 1))
                         for T in range(n + 1))
            kept_later = any(kept(Q, R[run[T]]) for T in range(n + 1))
            if relied != kept_later:
                note('a late look and kept disagree')
            if not kept(Q, R[s]) and kept_later:
                computes = True
        if computes == comes_back:
            note('computing something and the start coming back disagree')
        if len(set(f)) == n and not comes_back:
            note('no two arrows meet and the start never came back')


machines = 0
for n in range(1, 6):
    for f in product(range(n), repeat=n):
        check_machine(n, [f], full=True)
        check_one_rule(n, f)
        machines += 1
for n in range(1, 5):
    maps = list(product(range(n), repeat=n))
    for f in maps:
        for g in maps:
            check_machine(n, [f, g], full=(n <= 3))
            machines += 1

# The pencil computer of chapter zero: 3 goes to 4, 4 to 5, 5 to 5.
pencil = (1, 2, 2)
Rp = reach_sets(3, [pencil])
at_three = 0b001
if kept(at_three, Rp[0]) or not kept(at_three, Rp[1]):
    note('leaving 3 should settle whether it is at 3')
if any((not kept(Q, Rp[2])) for Q in range(8)):
    note('at 5 everything should be kept')
loop = (1, 0)
Rl = reach_sets(2, [loop])
if any(kept(Q, Rl[0]) != kept(Q, Rl[1]) for Q in range(4)):
    note('a loop should settle nothing')

# ---- the stopping definition: the run ends when there is no next place ----
stopping = 0
for n in range(1, 5):
    for nxt in product([None] + list(range(n)), repeat=n):
        go = tuple(x if nxt[x] is None else nxt[x] for x in range(n))
        R = reach_sets(n, [go])
        for out in product(range(2), repeat=n):
            stopping += 1
            for s in range(n):
                run = [s]
                for _ in range(n + 1):
                    run.append(go[run[-1]])
                for a in range(2):
                    stops_with = any(nxt[x] is None and out[x] == a for x in run)
                    box = sum(1 << x for x in range(n) if nxt[x] is None and out[x] == a)
                    up_and_stays = any((box >> x) & 1 and kept(box, R[x]) for x in run)
                    if stops_with != up_and_stays:
                        note('stopping with an answer is not a box that stays')
                    if stops_with and nxt[s] is not None and kept(box, R[s]):
                        note('a run that stopped later did not raise the box')

# ---- Turing's figures: each tick prints a figure or nothing, and never unprints ----
figures = 0
for k in range(1, 4):
    for ctrl in product(range(k), repeat=k):
        for prints in product((None, 0, 1), repeat=k):
            figures += 1
            for q0 in range(k):
                q, tape, seen = q0, (), []
                for _ in range(7):
                    seen.append(tape)
                    if prints[q] is not None:
                        tape = tape + (prints[q],)
                    q = ctrl[q]
                for t, early in enumerate(seen):
                    for late in seen[t:]:
                        if late[:len(early)] != early:
                            note('a figure was unprinted')

# ---- the limit definition: the guess shown now, right from some tick on ----
limits = 0
for n in range(1, 5):
    for f in product(range(n), repeat=n):
        R = reach_sets(n, [f])
        for guess in product(range(2), repeat=n):
            limits += 1
            for s in range(n):
                run = [s]
                for _ in range(3 * n + 2):
                    run.append(f[run[-1]])
                for a in range(2):
                    in_the_limit = any(all(guess[run[t]] == a for t in range(T, T + 2 * n + 1))
                                       for T in range(n + 1))
                    box = sum(1 << x for x in range(n) if guess[x] == a)
                    up_and_stays = any((box >> run[T]) & 1 and kept(box, R[run[T]])
                                       for T in range(n + 1))
                    if in_the_limit != up_and_stays:
                        note('the limit is not a box that stays')

print('machines:', machines, '| stopping machines:', stopping,
      '| printing machines:', figures, '| guessing machines:', limits)
print('failures:', len(fails), sorted(set(fails))[:10])
