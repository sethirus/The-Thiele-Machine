"""Checks of the chapter's argument that a machine which mixes answers and
throws nothing away gets no further than pennies.

The machine has S registers, blank at the start.  A step adds the answer to
square k into one register.  It may do that while some other register holds
the answer to k-1 and nothing else, or always if k is 1.  Adding an answer
into a register that already has it takes it back out.  Nothing else is
allowed.

The chapter sorts the steps by what the register held before:
    on         it was blank; now it holds the answer whole (its penny)
    off        it held that answer and nothing else; now it is blank
    mix in     it held other things and not this answer
    take out   it held this answer along with other things
and argues two things.  A play with no taking out is a play of the penny game
with mixing laid over it.  And any play can be played again with no taking
out and end with the same thing in every register.

Checked here:

1.  Every play, for two and three registers.  The machine is searched to the
    end with all four kinds of step and again with taking out forbidden.
    Every setting of the registers that comes up one way comes up the other.
    The farthest answer held whole is one less than 2 to the S.

2.  The chapter's recipe for doing without a taking out, run on random plays
    of two to six registers.  Each play is rewritten, one taking out at a
    time, into a play with none.  A referee that knows only the machine's
    rule passes every step of the rewritten play and checks that every
    register ends holding what it held in the original.

3.  The mixing-in steps are then struck out of the rewritten play, and a
    second referee that knows only the penny game passes what is left: a
    penny goes on a blank register beside the penny before it and comes off
    the same way.  Every answer the machine holds whole at the end is one of
    those pennies.

A search that stops at answer n is a search of the whole machine up to n:
strike every answer past n out of every register and drop the steps that
added them, and what is left is still a legal play.

Four registers are too many settings for the time the tests allow.  Run with
--four to search them here (six minutes): 7058242 settings with answers up to
16, the same with no taking out, farthest whole answer 15.  The tests don't
run that.  ch22_mixwall_boards.py and ch22_mixwall_search.cpp do the same job
for a machine that may also add one register into another.
"""
import random
import sys

fails = []


def kind(held, e):
    if held == 0:
        return 'on'
    if held == e:
        return 'off'
    return 'take out' if held & e else 'mix in'


def steps(R, n):
    """Every legal step from the registers R: (k, register, kind)."""
    out = []
    for k in range(1, n + 1):
        e = 1 << (k - 1)
        gates = [j for j, r in enumerate(R) if r == e >> 1] if k > 1 else None
        for i in range(len(R)):
            if k == 1 or any(j != i for j in gates):
                out.append((k, i, kind(R[i], e)))
    return out


def every_play(S, n, taking_out):
    start = tuple([0] * S)
    seen, frontier = {start}, [start]
    while frontier:
        nxt = []
        for R in frontier:
            for k, i, what in steps(R, n):
                if what == 'take out' and not taking_out:
                    continue
                Q = list(R)
                Q[i] ^= 1 << (k - 1)
                Q = tuple(sorted(Q))
                if Q not in seen:
                    seen.add(Q)
                    nxt.append(Q)
        frontier = nxt
    return seen


settings = 0
for S in (2, 3, 4) if '--four' in sys.argv else (2, 3):
    n = 2 ** S
    with_it = every_play(S, n, True)
    without = every_play(S, n, False)
    settings += len(with_it)
    far = max(r.bit_length() for R in with_it for r in R if r and r & (r - 1) == 0)
    if with_it != without:
        fails.append('S=%d: %d settings with taking out, %d without' % (S, len(with_it), len(without)))
    if far != 2 ** S - 1:
        fails.append('S=%d: farthest whole answer %d' % (S, far))
    print('S=%d, answers up to %d: %d settings of the registers, the same %d with no taking out; '
          'farthest whole answer %d' % (S, n, len(with_it), len(without), far))


# --------------------------------------------------- the recipe, run
def run(play, S):
    """Referee a play by the machine's rule alone.  Returns the registers and each step's kind."""
    R, kinds = [0] * S, []
    for k, i in play:
        e = 1 << (k - 1)
        assert k == 1 or any(R[j] == e >> 1 for j in range(S) if j != i), (k, i)
        kinds.append(kind(R[i], e))
        R[i] ^= e
    return R, kinds


def random_play(S, n, length, most):
    R, play, taken = [0] * S, [], 0
    for _ in range(length):
        opts = steps(tuple(R), n)
        if taken >= most:
            opts = [m for m in opts if m[2] != 'take out']
        if not opts:
            break
        weights = [{'on': k * k, 'off': k, 'mix in': 2 * k, 'take out': 30}[what] for k, _, what in opts]
        k, i, what = random.choices(opts, weights)[0]
        taken += what == 'take out'
        R[i] ^= 1 << (k - 1)
        play.append((k, i))
    return play


def one_taking_out_fewer(play, S):
    """The chapter's recipe, applied to the first taking out in the play."""
    _, kinds = run(play, S)
    t = kinds.index('take out')
    a, i = play[t]
    into = [j for j in range(t) if play[j][1] == i]          # the earlier steps into that register
    went_on = max(j for j in into if kinds[j] == 'on')       # when its penny went on
    if play[went_on][0] != a:
        # a was mixed in: strike out the mixing in and the taking out
        mixed = max(j for j in into if play[j][0] == a)
        return play[:mixed] + play[mixed + 1:t] + play[t + 1:]
    # a is the penny: b is the first answer mixed in on top of it
    first = min(j for j in into if j > went_on)
    b = play[first][0]
    tail = play[first + 1:t]
    pennies_only = [m for m, what in zip(tail, kinds[first + 1:t]) if what in ('on', 'off')]
    return (play[:first] + pennies_only + [(a, i)] + pennies_only[::-1] + [(b, i)] + tail + play[t + 1:])


def penny_referee(play, S):
    """The penny game: a register holds one penny or none."""
    reg = [None] * S
    for k, i in play:
        assert k == 1 or any(reg[j] == k - 1 for j in range(S) if j != i), (k, i)
        if reg[i] is None:
            reg[i] = k
        else:
            assert reg[i] == k, (k, i)
            reg[i] = None
    board = {p for p in reg if p is not None}
    return reg, board


random.seed(22)
rewritten = removed = of_a_penny = longest = 0
for S in (2, 3, 4, 5, 6):
    for trial in range(80):
        play = random_play(S, 3 * S + 4, 60 + 20 * S, 8)
        try:
            target, kinds = run(play, S)
            new = play
            while True:
                _, kinds = run(new, S)
                if 'take out' not in kinds:
                    break
                t = kinds.index('take out')
                before = len(new)
                new = one_taking_out_fewer(new, S)
                removed += 1
                of_a_penny += len(new) > before
            end, kinds = run(new, S)
            if end != target:
                fails.append('S=%d trial %d: a register ends holding something else' % (S, trial))
            pennies, board = penny_referee([m for m, what in zip(new, kinds) if what in ('on', 'off')], S)
            for i, r in enumerate(end):
                if r and r & (r - 1) == 0 and pennies[i] != r.bit_length():
                    fails.append('S=%d trial %d: a whole answer that is not a penny' % (S, trial))
                if (r == 0) != (pennies[i] is None):
                    fails.append('S=%d trial %d: a register blank in one play and not the other' % (S, trial))
            if board and max(board) > 2 ** S - 1:
                fails.append('S=%d trial %d: a penny past the wall' % (S, trial))
            rewritten += 1
            longest = max(longest, len(new))
        except AssertionError as err:
            fails.append('S=%d trial %d: illegal step %s' % (S, trial, err))

print('settings searched: %d' % settings)
print('plays rewritten with no taking out and refereed: %d (%d takings out removed, %d of them of a penny '
      'with something mixed in on top; longest rewritten play %d steps)' % (rewritten, removed, of_a_penny, longest))
for f in fails[:20]:
    print('FAIL', f)
print('failures: %d' % len(fails))
sys.exit(1 if fails else 0)
