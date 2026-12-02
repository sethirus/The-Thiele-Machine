"""Chapter twenty-three: putting a square back to blank, round after round.

A square, and a machine with F spare bits it knows are blank.  Each round an
unknown bit lands on the square and the machine has to leave the square blank.

Losing nothing: each round the machine may use any one-to-one map of square
and spares together, a different one each round if it likes.  Every such map
is tried, for F = 0, 1 and 2.  The most rounds it can finish is F.

Writing blank over the square: every round finishes, on one square, and two
arrows meet each time.
"""
from itertools import permutations

fails = []


def most_rounds(F):
    states = [(sq, sp) for sq in (0, 1) for sp in range(2 ** F)]
    index = {s: i for i, s in enumerate(states)}
    perms = list(permutations(range(len(states))))
    seen = {}

    def go(possible):
        if possible in seen:
            return seen[possible]
        seen[possible] = 0
        # an unknown bit lands on the square: either value, beside whatever the spares may hold
        dirty = [index[(sq, sp)] for sq in (0, 1) for sp in {sp for _, sp in possible}]
        best, tried = 0, set()
        for p in perms:
            after = frozenset(states[p[i]] for i in dirty)
            if after in tried:
                continue
            tried.add(after)
            if all(sq == 0 for sq, _ in after):
                best = max(best, 1 + go(after))
        seen[possible] = best
        return best

    return go(frozenset({(0, 0)}))


for F in (0, 1, 2):
    got = most_rounds(F)
    print('nothing lost, %d spare blank bits: most rounds finished = %d' % (F, got))
    if got != F:
        fails.append('F = %d: finished %d rounds' % (F, got))

# the swap that does it: round j trades the square with spare bit j
for F in (1, 2, 3, 4):
    for dropped in range(2 ** F):
        square, spares = 0, [0] * F
        for j in range(F):
            square = (dropped >> j) & 1
            square, spares[j] = spares[j], square
            if square != 0:
                fails.append('swap left a mark')
        if sum(b << j for j, b in enumerate(spares)) != dropped:
            fails.append('swap lost what was dropped')

# writing blank over whatever is there
wipe = {0: 0, 1: 0}
if len(set(wipe.values())) != 1:
    fails.append('wipe does not merge')
for rounds in (1, 10, 1000):
    square = 0
    for r in range(rounds):
        square = (r * 7 + 3) % 2          # whatever lands
        square = wipe[square]
        if square != 0:
            fails.append('wipe left a mark')
print('writing blank over it: 1000 rounds on one square, two arrows on blank each round')
print('failures:', len(fails), sorted(set(fails))[:10])
