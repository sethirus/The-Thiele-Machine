"""Changing row choices, one fixed choice, and the rounded desk."""
from fractions import Fraction
from itertools import product

from research.frame.button_room import Desk, example
from research.frame.growth import row_play


def apply(desk, policy, column):
    maps = (*desk.buttons, tuple(range(desk.n)))
    tickets = (*desk.tickets, 1)
    return tuple(sum(column[x] for x, dst in enumerate(maps[a]) if dst == y)
                 * Fraction(1, tickets[a]) for y, a in enumerate(policy))


def test_changing_rows_outperform_every_stationary_policy():
    desk = Desk(4, frozenset(range(4)), ((0, 0, 1, 1), (1, 0, 0, 0)), (1, 1))
    static = dict.fromkeys(product(range(3), repeat=4), desk.initial)
    changing = {desk.initial}
    expected = [(3, 2, 1, 1), (5, 3, 1, 1), (8, 5, 1, 1)]
    assert list(desk.rows(3))[1:] == expected
    for optimum, fixed in zip(expected, [3, 4, 6], strict=True):
        changing = {apply(desk, p, v) for p in static for v in changing}
        static = {p: apply(desk, p, v) for p, v in static.items()}
        assert tuple(map(max, zip(*changing))) == optimum
        assert optimum in changing
        assert max(map(max, static.values())) == fixed


def test_critical_linear_growth_survives_without_rounding():
    desk = example(True, 2)
    v = desk.initial
    for t, row in enumerate(desk.rows(64)):
        assert v[2] == v[3] == 1 + Fraction(t, 2)
        assert max(row) == 1 + t
        assert max(row) <= 2 * v[2]
        v = apply(desk, (2, 2, 0, 1), v)


def test_reachable_ones_can_require_a_head_start():
    desk = Desk(4, frozenset({0}), ((1, 1, 1, 3), (0, 2, 2, 3)), (1, 3))
    u = (1, 1, 1, 0)
    v = apply(desk, (2, 0, 1, 2), u)
    assert v == (1, 3, Fraction(2, 3), 0)
    assert desk.minimum(1) < max(v) <= desk.minimum(1 + desk.n)
    assert all(row[3] == 0 for row in desk.rows(5))


def test_game_source():
    row_play.check()


def test_integer_rescaling_hides_the_critical_degree():
    # Enumerate every independently selected row at each step. One policy
    # must attain all four coordinates together, even with retention scaled.
    for second in (False, True):
        desk = example(second, 2)
        scaled = desk.initial
        for t, rounded in enumerate(desk.rows(24)):
            power = 2**t
            peak = power + t*power//2 if second else 2*power-1
            assert scaled == (power, power, peak, peak)
            assert max(rounded) == (t+1 if second else min(t+1, 2))
            options = {tuple(2*x for x in apply(desk, policy, scaled))
                       for policy in product(range(3), repeat=4)}
            scaled = tuple(map(max, zip(*options)))
            assert scaled in options
