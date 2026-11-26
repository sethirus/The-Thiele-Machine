"""Chapter twenty-two: a record and a tally beside any machine.

The machine underneath: a counter that steps round 0, 1, 2 or stays.  Beside
it, two cups and a tally.  Check c passes when the counter stands on c + 1;
made while it passes, it turns cup c up; either way it adds its price, 1, to
the tally.  The counter's own moves are free and do not touch the cups.

Every run of up to six moves from the clean start is tried.
"""
from itertools import product

fails = []
BASE = ('step', 'stay')
CHECKS = (0, 1)
MOVES = [('base', b) for b in BASE] + [('check', c) for c in CHECKS]


def base_step(s, b):
    return (s + 1) % 3 if b == 'step' else s


def step(state, move):
    s, cups, tally = state
    if move[0] == 'base':
        return (base_step(s, move[1]), cups, tally)
    c = move[1]
    if s == c + 1:
        cups = tuple(1 if i == c else v for i, v in enumerate(cups))
    return (s, cups, tally + 1)


start = (0, (0, 0), 0)
by_transcript = {}
for length in range(7):
    for run in product(MOVES, repeat=length):
        state, alone = start, 0
        for mv in run:
            before = state
            state = step(state, mv)
            if any(a > b for a, b in zip(before[1], state[1])):
                fails.append('a cup came down')
            if state[1] != before[1] and state[2] - before[2] < 1:
                fails.append('a cup went up unpaid')
            if mv[0] == 'base':
                alone = base_step(alone, mv[1])
                if state[1:] != before[1:]:
                    fails.append('a move of the machine touched the cups or the tally')
        if state[0] != alone:
            fails.append('covered, the machine is not where it would be alone')
        steps = tuple(mv[1] for mv in run if mv[0] == 'base')
        by_transcript.setdefault((start[0], steps, state[0]), set()).add((state[1], state[2]))

# one transcript underneath, more than one record: so no function of the transcript gives the record
split = [t for t, seen in by_transcript.items() if len({cups for cups, _ in seen}) > 1]
if not split:
    fails.append('no two runs share the steps underneath and differ in the cups')
for cup in CHECKS:
    for t, seen in by_transcript.items():
        ups = {cups[cup] for cups, _ in seen}
        if 1 in ups and 0 not in ups:
            fails.append('some transcript only ever goes with the cup up')
# everything the machine underneath shows, it shows with every cup down and nothing on the tally
for t, seen in by_transcript.items():
    if ((0, 0), 0) not in seen:
        fails.append('a transcript that needs a check')

# written into the state instead: the same cups as part of what the machine holds, and one added rule
states = [(s, cups) for s in range(3) for cups in product((0, 1), repeat=2)]
rub_out = {st: (st[0], (0, 0)) for st in states}
print_it = {st: (st[0], (1, 1)) for st in states}
if not any(sum(rub_out[st][1]) < sum(st[1]) for st in states):
    fails.append('the added rule lowers nothing')
if not any(sum(print_it[st][1]) > sum(st[1]) for st in states):
    fails.append('the added rule prints nothing')

print('transcripts underneath:', len(by_transcript), '| with more than one record:', len(split))
print('failures:', len(fails), sorted(set(fails))[:10])
