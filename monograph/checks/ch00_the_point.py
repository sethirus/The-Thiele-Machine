"""Exhaustive checks of the claims in the opening chapter, the point, on small cases.

The chapter's rules are taken as given here, as on the page: a place is said by its
numbers; a point is nothing but its edge, so its state is its latch; the latch is open
or shut one of two ways, and it stays shut the way it shut.
"""
from itertools import product, combinations

OPEN, IS, ISNT = 'open', 'shut as the point', 'shut as not the point'
STATES = [OPEN, IS, ISNT]
MOVES = ['go in, shutting as the point', 'go in, shutting as not the point']


def go_in(s, m):
    """Going in shuts an open latch one way or the other; a shut latch stays as it is."""
    if s != OPEN:
        return s
    return IS if m == MOVES[0] else ISNT


def shut(s):
    return s != OPEN


fails = []

# 1. Zero dimensions, one place: every place said with no numbers has the same numbers.
for k in range(0, 4):
    for v, w in product(product(range(3), repeat=k), repeat=2):
        if k == 0 and v != w:
            fails.append('two places with no numbers')
    if k >= 1 and len(set(product(range(3), repeat=k))) < 2:
        fails.append(('places in', k))

# 2. With one number, every finite list of numbers misses one.
for n in range(0, 9):
    for subset in combinations(range(n + 2), n):
        if all(x in subset for x in range(n + 2)):
            fails.append(('line room', subset))

# 3. The rules allow three ways to be.
if len(STATES) != 3:
    fails.append('three ways')

# 4. Under the rules, every move that settles the point lands two states on one,
#    over every possible move on the three states.
for images in product(STATES, repeat=3):
    f = dict(zip(STATES, images))
    obeys = all(f[s] == s for s in STATES if shut(s))
    settles = shut(f[OPEN])
    if obeys and settles:
        if len(set(images)) == 3 or f[f[OPEN]] != f[OPEN]:
            fails.append(('no merge under the rules', images))

# 5. Even without the third rule: every move on the three states that settles the point
#    and never reopens a shut latch sends two states to one (three states onto two).
for images in product(STATES, repeat=3):
    f = dict(zip(STATES, images))
    keeps = all(shut(f[s]) for s in STATES if shut(s))
    if keeps and shut(f[OPEN]) and len(set(images)) == 3:
        fails.append(('no merge', images))

# 6. Going in obeys the rules, and a run that settles it is open then going in once.
if any(go_in(s, m) != s for s in STATES for m in MOVES if shut(s)):
    fails.append('going in reopens')
if shut(OPEN) or not shut(go_in(OPEN, MOVES[0])):
    fails.append('settling run')

# 7. The toll holds with a tally mark on each move, and fails at zero.
for price in (0, 1):
    toll = all(price >= 1 for s in STATES for m in MOVES if not shut(s) and shut(go_in(s, m)))
    if toll != (price == 1):
        fails.append(('toll', price))

# 8. Inside the point the moves that settle and the moves where two arrows meet are the same moves.
settling = {m for m in MOVES if any(not shut(s) and shut(go_in(s, m)) for s in STATES)}
merging = {m for m in MOVES if len({go_in(s, m) for s in STATES}) < len(STATES)}
if settling != merging:
    fails.append(('settling vs merging', settling, merging))

# 9. Asked only whether it's shut, going in moves like the latch: both answers go to shut.
for s in STATES:
    for m in MOVES:
        if shut(go_in(s, m)) is not True:
            fails.append(('latch', s, m))

# 10. Swapping the two shut labels everywhere turns every arrow into an arrow.
swap = {OPEN: OPEN, IS: ISNT, ISNT: IS}
swap_move = {MOVES[0]: MOVES[1], MOVES[1]: MOVES[0]}
for s in STATES:
    for m in MOVES:
        if swap[go_in(s, m)] != go_in(swap[s], swap_move[m]):
            fails.append(('swap', s, m))

# 11. Going up: on a line, stepping one place over never lands two places on one.
if len({n + 1 for n in range(500)}) != 500:
    fails.append('line merges')

# 12. A clock asked only whether it has ticked yet moves like the point's latch.
def ticked(n):
    return OPEN if n == 0 else IS

for n in range(0, 100):
    if ticked(n + 1) != go_in(ticked(n), MOVES[0]):
        fails.append(('clock', n))

print('failures:', len(fails))
for f in fails:
    print(f)
