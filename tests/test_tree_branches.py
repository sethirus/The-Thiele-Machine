"""Replay actual toggles behind the two load lists, including revisits."""
from itertools import combinations

import pytest

from research.uncomputation.tree_clock_tools.liu import canon, exact_peak, liu_merge

KIDS = ({1, 2}, {3, 4}, {5, 6}, set(), set(), set(), set())
LEFT, RIGHT = (1, 3, 4), (2, 5, 6)


def movie(moves):
    current = set()
    levels = [0]
    for v in moves:
        if not KIDS[v] <= current:
            raise ValueError(f"missing child at {v}")
        current.symmetric_difference_update([v])
        levels.append(len(current))
    return current, levels


def walks(sites, down=frozenset(), steps=()):
    yield steps
    if len(steps) < 4:
        for v in sites:
            if KIDS[v] <= down:
                yield from walks(sites, down ^ {v}, steps + (v,))


def play(a, c, slots):
    turns = set(slots)
    x, y = iter(a), iter(c)
    return tuple(next(x if i in turns else y) for i in range(len(a) + len(c)))


def reports(levels):
    return tuple(max(levels[1 + max((j for j, x in enumerate(levels) if x < i),
                                    default=-1):]) for i in range(levels[-1] + 1))


def test_whose_turn_cannot_be_read_off_total():
    a, c = (3, 4, 1, 3), (5, 6, 2, 5)
    assert movie(a + c) == movie(c + a) == ({1, 2, 4, 6}, [0, 1, 2, 3, 2, 3, 4, 5, 4])
    assert movie(a + c + (0,))[0] == {0, 1, 2, 4, 6}
    with pytest.raises(ValueError, match="missing child at 0"):
        movie(c + (0,))


def test_every_short_pair_and_every_interleaving():
    revisits = False
    for a in walks(LEFT):
        left, x = movie(a)
        revisits |= any(a.count(v) > 2 for v in LEFT)
        for c in walks(RIGHT):
            right, y = movie(c)
            observed = set()
            for turns in combinations(range(len(a) + len(c)), len(a)):
                ms = play(a, c, turns)
                final, z = movie(ms)
                assert final == left | right
                assert tuple(v for v in ms if v in LEFT) == a
                assert tuple(v for v in ms if v in RIGHT) == c
                i = j = 0
                for t, v in enumerate(ms, 1):
                    i += v in LEFT
                    j += v in RIGHT
                    assert z[t] == x[i] + y[j]
                observed.add(reports(z))
            # Independently minimizing each floor could produce a fictitious
            # combination. Require the whole vector on one legal play.
            best = tuple(map(min, zip(*observed, strict=True)))
            assert best in observed
            assert best == reports(liu_merge(canon(x), canon(y)))
            assert best[0] == exact_peak(x, y)
    assert revisits


def test_early_lift_frees_the_seventh_penny():
    late, original = movie((3, 4, 1, 5, 6, 2, 0, 3))
    early, edited = movie((3, 4, 1, 3, 5, 6, 2, 0))
    assert early == late == {0, 1, 2, 4, 5, 6}
    assert (max(original), max(edited)) == (7, 6)
