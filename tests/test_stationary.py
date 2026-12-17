"""Compare 92d, rooted trees and the two exact integer formulas."""
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
from math import gcd

import pytest

from research.frame.button_room import Desk
from research.frame.growth.reserve import family, least
from research.frame.growth.stationary import budgets, choices, cutoff, sources, trees


def count(walk, root):
    total = 0
    for nxt in product(*[(root,) if i == root else row for i, row in enumerate(walk)]):
        seen = {root}
        for _ in range(len(nxt)-1):
            seen.update(i for i, y in enumerate(nxt) if y in seen)
        total += len(seen) == len(walk)
    return total


def test_sources():
    sources()


@pytest.mark.parametrize("p", [*range(8), 18])
def test_cutoff(p):
    d = cutoff(p)
    a = (10*2**p - (-1)**p)//3
    v = [a, a+2**p]
    for _ in range(p):
        v.append((v[-2]+v[-1])//2)
    v.extend([2*a, a+2**(p+1)])
    assert trees(d) == tuple(v)
    assert budgets(d) == (Fraction(2), 2*a)
    assert d.step(v + [2*a]) == tuple(v + [2*a])
    if p < 6:
        assert d.lifetime(2*a) is None
        assert d.lifetime(2*a-1) is not None


@pytest.mark.parametrize("m", [2, 3, 4, 8, 20])
def test_ledger_family(m):
    d = family(m)
    v = least(m)[:-1]
    assert trees(d) == v
    assert budgets(d) == (Fraction(v[1], v[0]), v[1])


def test_all_four_place_walks():
    # All 3^4 simple two-out lists, even those not strongly connected.
    connected = 0
    for walk in product(*(combinations(set(range(4))-{i}, 2) for i in range(4))):
        d = Desk(5, frozenset(range(5)), tuple(
            tuple(4 if i == b else b if b in walk[i] else i for i in range(4)) + (4,)
            for b in range(4)), (2,)*4)
        assert choices(d) == walk
        a = tuple(count(walk, r) for r in range(4))
        if not min(a):
            with pytest.raises(ValueError, match="strongly connected"):
                trees(d)
            continue
        connected += 1
        assert trees(d) == a
        frac, width = budgets(d)
        assert d.lifetime(width) is None
        assert width == 1 or d.lifetime(width-1) is not None
        assert max(a) <= 8
        assert frac >= 2 or width == 1
        assert width/frac == min(a)//gcd(*a)
    # A proper closed component needs three vertices. They are forced,
    # leaving four choices for the outsider and three for its two arcs.
    assert connected == 3**4 - 4*3


def test_domain():
    d = cutoff(0)
    with pytest.raises(ValueError, match="all starts"):
        trees(replace(d, starts=frozenset({0})))
    with pytest.raises(ValueError, match="twice"):
        trees(replace(d, buttons=((4, 1, 2, 3, 4),)+d.buttons[1:]))
    with pytest.raises(ValueError, match="arrival-list"):
        trees(replace(d, buttons=((0, 1, 2, 3, 4),)+d.buttons[1:]))


def test_equal_denominators():
    # Check the two actual button maps independently of the finite Lean
    # proof, by counting rooted trees and iterating the width recurrence.
    cases = [
        ([(5, 6), (2, 6), (3, 5), (4, 5), (2, 3), (4, 6), (0, 1)],
         (5, 5, 7, 8, 9, 10, 10), 23),
        ([(2, 5), (2, 5), (3, 5), (4, 6), (3, 6), (4, 6), (0, 1)],
         (6, 6, 6, 7, 8, 9, 12), 26)]
    profiles = []
    for walk, primitive, last in cases:
        buttons = tuple(tuple(7 if x == i else i if i in walk[x] else x
                              for x in range(7)) + (7,) for i in range(7))
        desk = Desk(8, frozenset(range(8)), buttons, (2,)*7)
        profiles.append([sorted(f.count(y) for y in range(8)) for f in buttons])
        raw = tuple(count(walk, i) for i in range(7))
        assert trees(desk) == raw
        assert tuple(x//gcd(*raw) for x in raw) == primitive
        assert sum(primitive) == 54
        assert budgets(desk) == (Fraction(2), max(primitive))
        assert desk.lifetime(max(primitive)) is None
        assert desk.lifetime(max(primitive)-1) == last
    assert profiles[0] == profiles[1]
