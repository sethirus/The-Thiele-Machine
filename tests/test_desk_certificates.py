"""Test the finite hypotheses directly, including adverse choices of row."""
from itertools import product
from math import comb

import pytest

from research.frame.button_room import Desk, example
from research.frame.growth.certificate import cutoff, verify
from research.frame.growth.paths import classify


def test_unlimited_budget_is_a_different_question():
    desk = Desk(3, frozenset(range(3)), ((2, 2, 2),), (2,))
    # C feeds itself, so the least reserve is (1,1,2).
    assert desk.lifetime(1) == 0
    assert desk.lifetime(2) is None
    assert cutoff(desk, 1) == 1
    with pytest.raises(ValueError):
        cutoff(desk, 0)


def test_clearing_denominators_can_break_a_fixed_budget():
    desk = Desk(6, frozenset(range(6)),
                ((3, 3, 3, 0, 1, 2), (4, 4, 4, 0, 1, 2), (5, 1, 2, 5, 5, 0)),
                (2, 2, 2))
    # Divide this feasible reserve by two. Every weight lies in [1,2].
    doubled = (2, 2, 2, 3, 3, 4)
    assert desk.step(doubled) == doubled
    assert desk.lifetime(2) == 1
    assert desk.lifetime(3) == 4
    assert desk.lifetime(4) is None


def test_cutoff_all_two_place_desks():
    for buttons in product(product(range(2), repeat=2), repeat=2):
        for starts in ({0}, {1}, {0, 1}):
            for tickets in product((1, 2), repeat=2):
                desk = Desk(2, frozenset(starts), buttons, tickets)
                for width in range(1, 7):
                    passed = desk.minimum(cutoff(desk, width)) <= width
                    assert passed == (desk.lifetime(width) is None)


@pytest.mark.parametrize("degree", [0, 1, 2, 3, 5, 12])
def test_chain_of_persistent_sums(degree):
    places = range(degree+1)
    buttons = tuple(tuple(x + (x == i) for x in places) for i in range(degree))
    desk = Desk(degree+1, frozenset(places), buttons, (1,)*degree)
    cols = tuple(tuple(int(x >= j) for x in places) for j in places)
    assert verify(desk, cols) == (degree, degree, 1)
    for t, row in enumerate(desk.rows(32)):
        assert row == tuple(sum(comb(t, j) for j in range(x+1)) for x in places)


def test_critical_and_exponential():
    assert verify(example(True, 2), ((2, 2, 1, 1), (0, 0, 1, 1))) == (1, 3, 2)
    desk = Desk(4, frozenset(range(4)),
                ((0, 0, 2, 3), (1, 1, 2, 3), (2,)*4, (3,)*4), (1,)*4)
    assert verify(desk, ((1, 1, 1, 1), (0, 0, 1, 1)), base=2) == (1, 3, 1)


def test_unsound_proposals():
    with pytest.raises(ValueError, match="tight"):
        verify(example(True, 2), ((1, 1, 1, 1), (0, 0, 1, 1)))
    with pytest.raises(ValueError, match="Uncovered"):
        verify(example(True, 2), ((1, 1, 1, 1),))
    with pytest.raises(ValueError, match="highest"):
        verify(example(False, 3), ((1,)*4, (0,)*4))
    desk = Desk(3, frozenset({2}), ((0, 0, 2), (1, 1, 2)), (1, 1))
    with pytest.raises(ValueError, match="Unreachable"):
        verify(desk, ((1, 1, 1),))
    assert verify(desk, ((0, 0, 1),)) == (0, 2, 1)


@pytest.mark.parametrize("m", [2, 3, 4, 5, 6, 7, 8, 20, 60])
def test_exponential_reserve(m):
    from research.frame.growth.reserve import family, least
    desk, row = family(m), least(m)
    assert desk.step(row) == row
    assert max(row) == (5*2**m + (-1)**m)//3
    assert max(row) <= 3 * min(row)
    for i, button in enumerate(desk.buttons):
        assert button[-1] == button[i] == desk.n-1
        assert sum(row[x] for x, y in enumerate(button) if y == i) == 2*row[i]
    if m <= 8:
        # Iterate from the actual start independently of the closed form.
        prev = desk.initial
        for _ in range(cutoff(desk, max(row))):
            new = desk.step(prev)
            if new == prev:
                break
            prev = new
        assert prev == row == new


@pytest.mark.parametrize("m", range(2, 8))
def test_all_whole_states_and_unused_sockets(m):
    from research.frame.growth.reserve import Wheel, family
    wheel, desk = Wheel(m), family(m)
    for a, button in enumerate(desk.buttons):
        image = {}
        for old in product(range(desk.n), range(wheel.width)):
            state, ticket = wheel.press(a, old)
            if old[1] < wheel.counts[old[0]]:
                assert state[0] == button[old[0]]
                assert 0 <= state[1] < wheel.counts[state[0]]
            assert (state, ticket) not in image
            image[state, ticket] = old
        for x, j, c in product(range(desk.n), range(wheel.width), range(2)):
            assert wheel.undo(a, (x, j), c) == image.get(((x, j), c))


def test_large_wheel_boundaries_and_recovery():
    from research.frame.growth.reserve import Wheel
    wheel = Wheel(20)
    assert wheel.width == 1747627
    for a, sources in enumerate(wheel.piles):
        for x in (*sources, a, wheel.shut):
            for j in {0, wheel.counts[x]-1, wheel.width-1}:
                out, ticket = wheel.press(a, (x, j))
                assert wheel.undo(a, out, ticket) == (x, j)
    state = (21, 0)
    buttons = (1, 2, 3, 4, 4)
    tickets = []
    for a in buttons:
        state, ticket = wheel.press(a, state)
        tickets.append(ticket)
    assert state == (22, 1267029)
    assert tickets == [0, 1, 0, 1, 1]
    for a, ticket in zip(reversed(buttons), reversed(tickets)):
        state = wheel.undo(a, state, ticket)
    assert state == (21, 0)
    for bad in [(-1, 0), (23, 0), (1, wheel.width)]:
        with pytest.raises(ValueError):
            wheel.press(0, bad)
    with pytest.raises(ValueError):
        wheel.undo(0, state, 2)


def test_walk_degree_and_its_limits():
    assert classify(Desk(1, frozenset({0}), (), ())).degree == 0
    for d in (0, 1, 2, 5, 12):
        steps = tuple(tuple(x + (x == i) for x in range(d+1)) for i in range(d))
        desk = Desk(d+1, frozenset(range(d+1)), steps, (1,)*d)
        assert classify(desk).degree == d
        for t, row in enumerate(desk.rows(20)):
            assert max(row) == sum(comb(t, i) for i in range(d+1))
    # Both incoming edges exist, but on different buttons. Both are permutations.
    assert classify(Desk(2, frozenset({0}), ((1, 0), (0, 1)), (1, 1))).marks == ()
    # The spare cycle cannot be reached from 2.
    buttons = ((1, 1, 2), (0, 0, 2))
    assert classify(Desk(3, frozenset({2}), buttons, (1, 1))).degree == 0
    assert classify(Desk(3, frozenset({0}), buttons, (1, 1))).degree is None
    # The second source returns in one step, rather than being the target.
    desk = Desk(3, frozenset({0}), ((1, 2, 1),), (1,))
    assert classify(desk).marks == ((0, 0, 1, 2),)
    assert classify(desk).degree == 1
    with pytest.raises(ValueError, match="one ticket"):
        classify(Desk(2, frozenset({0}), ((1, 1),), (2,)))


def test_all_three_place_two_button_tables_against_counts():
    # Check concrete consequences with short uniform delays. No fitting to data.
    # A shortest path has length at most two, and a lap at most three.
    # A simple walk earns the most marks in the polynomial case, so H <= 1+2*3.
    for buttons in product(product(range(3), repeat=3), repeat=2):
        for mask in range(1, 8):
            starts = frozenset(i for i in range(3) if mask & (1 << i))
            desk = Desk(3, starts, buttons, (1, 1))
            growth = classify(desk)
            widths = [max(row) for row in desk.rows(42)]
            if growth.cycle is not None:
                assert growth.degree is None
                a, x, y, z = growth.cycle
                assert x != z and buttons[a][x] == buttons[a][z] == y
                assert all(widths[2+3*i] >= 2**i for i in range(14))
            else:
                d = growth.degree
                assert 0 <= d <= 2
                assert all(widths[7*m] >= m**d for m in range(1, 7))
                assert all(w <= 3**2 * (t+1)**d for t, w in enumerate(widths))


@pytest.mark.parametrize("degree", (0, 1, 2, 5))
@pytest.mark.parametrize("size,tickets", ((2, 1), (2, 2), (3, 2)))
def test_chained_groups_with_critical_and_fractional_base(degree, size, tickets):
    # Each target has its own button, pooling its group and the previous one.
    # Every competing row either keeps a single input or is empty.
    n = size * (degree + 1)
    places = range(n)
    buttons = tuple(tuple(y if y // size - x // size in (0, 1) else x
                          for x in places) for y in places)
    desk = Desk(n, frozenset(places), buttons, (tickets,) * n)
    if size % tickets == 0:
        columns = tuple(tuple(int(x // size >= j) for x in places)
                        for j in range(degree + 1))
        assert verify(desk, columns, base=size // tickets)[0] == degree
    for t, row in enumerate(desk.rows(60)):
        # With base 3/2 the unit rounding errors contribute a geometric
        # tail bounded by twice the unrounded solution, for every group.
        for x, count in enumerate(row):
            exact = size**t * sum(comb(t, j) for j in range(x // size + 1))
            scaled = tickets**t * count
            if size % tickets:
                assert exact <= scaled <= 3 * exact
            else:
                assert scaled == exact
