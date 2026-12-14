"""Checks of a job that has a toll built into it: saying whether any of n
bits is a 1, reading them once, with a fixed number of states to remember in.

The machine has W states.  It reads the bits one at a time, left to right.
At bit t it has two tables, one for a 0 and one for a 1, each saying which
state to go to from each state.  A table that sends two states to one is a
merge.  The step's charge is the base-two logarithm of the biggest pile either
of its tables makes, and the toll of the machine is the sum of the charges.

The claim in the chapter: a machine that answers "is any bit a 1?" for n
bits has n at most (W - 1) + (W / 2) * toll.  With W = 2^S that is
(2^S - 1) + toll * 2^(S-1).  A machine that answers "is the number of 1s
odd?" needs two states and no toll at all, for any n.

Checked here:

1.  Every machine there is, for two states and for four.  What matters about
    a machine after t bits is the state it is in if every bit so far was 0,
    and the set of states it could be in otherwise; the first must not be in
    the second, or some input with a 1 in it ends where the all-zero input
    ends.  The search carries every such pair forward through every pair of
    tables and keeps the cheapest way to each.

2.  The fewest bits of toll it finds for n bits is, every time, exactly what
    the claim asks, rounded up to a whole bit: n - 1 for two states, and
    0, 0, 0, 1, 1, 2, 2, 3, 3 for four states and one to nine bits.  So the
    claim is true of every machine of those sizes and no machine does better
    than the claim by a whole bit.

3.  Parity: the two tables "stay" and "swap" pile nothing up, and the state
    after n bits is the parity, for every input of up to twelve bits.
"""
import itertools
import math
import sys

fails = []


def fewest_toll(W, most):
    tables = list(itertools.product(range(W), repeat=W))
    # Minimise 2**bill, the exact product of the largest pile sizes.
    # A strict improvement can never disappear in a rounding tolerance.
    pile = {f: max(f.count(y) for y in set(f)) for f in tables}
    best = {(0, frozenset()): 1}
    found = []
    for n in range(1, most + 1):
        new = {}
        for (z, A), c in best.items():
            with_z = A | {z}
            for f0 in tables:
                z2 = f0[z]
                a0 = frozenset(f0[s] for s in A)
                if z2 in a0:
                    continue
                for f1 in tables:
                    a1 = frozenset(f1[s] for s in with_z)
                    if z2 in a1:
                        continue
                    key = (z2, a0 | a1)
                    cc = c * max(pile[f0], pile[f1])
                    if key not in new or cc < new[key]:
                        new[key] = cc
        best = new
        found.append(min(best.values()))
    return found


machines = 0
for W, most in ((2, 8), (4, 9)):
    found = fewest_toll(W, most)
    for n, product in enumerate(found, start=1):
        machines += 1
        asked = max(0.0, (n - (W - 1)) / (W / 2))
        rounded = max(0, (2 * (n - W + 1) + W - 1) // W)
        toll = math.log2(product)  # display only
        if product != 2 ** rounded:
            fails.append(f'W={W} n={n}: minimum product {product}, expected {2 ** rounded}')
        print('W=%d  n=%d  fewest toll found %.3f   the claim asks at least %.3f' % (W, n, toll, asked))

# 3. parity
for n in range(1, 13):
    for bits in itertools.product((0, 1), repeat=n):
        state = 0
        for b in bits:
            state = state ^ b      # the table for 0 stays, the table for 1 swaps: no pile
        if state != sum(bits) % 2:
            fails.append('parity wrong on %s' % (bits,))

print('sizes searched to the end: %d' % machines)
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
