"""Check fixed whole maps independently of the incoming-count recurrence."""
from itertools import product

import pytest

from research.frame.button_room import Desk, example


def check_wires(machine, horizon):
    width, maps = machine.wire(horizon)
    assert width == machine.minimum(horizon)
    universe = set(product(range(machine.n), range(width)))
    assert len(maps) == len(machine.tickets)
    for table, k in zip(maps, machine.tickets):
        assert table.keys() == universe
        assert len(set(table.values())) == len(universe)
        assert all((y, j) in universe and 0 <= tag < k for y, j, tag in table.values())
    seen = {(x, 0) for x in machine.starts}
    for _ in range(horizon):
        new = set()
        for table, f in zip(maps, machine.buttons):
            for x, i in seen:
                y, j, _ = table[x, i]
                assert y == f[x]
                new.add((y, j))
        seen.update(new)


def feasible(machine, width, horizon):
    # Enumerate all fixed functions on the whole state set, even on unused
    # settings. At most k equal outputs is exactly what k tags can separate.
    if horizon == 0:
        return True
    blank = {x * width for x in machine.starts}
    whole = range(machine.n * width)

    def choices(f, k):
        for table in product(whole, repeat=len(whole)):
            if all(table[p] // width == f[p // width] for p in blank):
                if max(table.count(y) for y in whole) <= k:
                    yield table

    for maps in product(*(choices(f, k) for f, k in zip(machine.buttons, machine.tickets))):
        seen = blank.copy()
        for _ in range(horizon):
            if any(table[p] // width != f[p // width] for p in seen
                   for f, table in zip(machine.buttons, maps)):
                break
            seen.update({table[p] for p in seen for table in maps})
        else:
            return True
    return False


def test_all_two_state_two_button_machines():
    for pair, starts, caps in product(product(product(range(2), repeat=2), repeat=2),
                                     ((0,), (1,), (0, 1)), product((1, 2), repeat=2)):
        machine = Desk(2, frozenset(starts), pair, caps)
        for t in range(4):
            check_wires(machine, t)
            for width in (1, 2):
                assert feasible(machine, width, t) == (machine.minimum(t) <= width)


def test_desks():
    for t in (*range(16), 1000):
        assert example(False, 1).minimum(t) == 1 + 2*t
        assert example(True, 1).minimum(t) == 2**(t+1) - 1
        assert example(False, 2).minimum(t) == min(t+1, 2)
        assert example(True, 2).minimum(t) == t+1
        for second in (False, True):
            assert example(second, 3).minimum(t) == 1
    for second, k in product((False, True), (1, 2, 3)):
        check_wires(example(second, k), 10)
    assert [[example(s, k).lifetime(21) for s in (False, True)] for k in (1, 2, 3)] == [
        [10, 3], [None, 20], [None, None],
    ]


def test_old_close_and_no_buttons():
    for k in range(5):
        desk = Desk(k+1, frozenset(range(k+1)), ((0,)*(k+1),), (1,))
        assert desk.minimum(11) == 1 + 11*k
        check_wires(desk, 11)
    empty = Desk(3, frozenset({2}), (), ())
    assert empty.minimum(30) == 1 and empty.lifetime(1) is None
    check_wires(empty, 0)


def test_parameters():
    for starts, buttons, tickets in [((), (), ()), ((2,), (), ()), ((1,), ((1,),), (1,)),
                                     ((1,), ((2, 0),), (1,)), ((1,), ((0, 0),), ()),
                                     ((0,), ((1, 1),), (0,))]:
        with pytest.raises(ValueError):
            Desk(2, frozenset(starts), buttons, tickets)
    with pytest.raises(ValueError):
        example(False, 1).wire(-1)
    with pytest.raises(ValueError):
        example(True, 2).lifetime(0)


def test_clear_and_exchange():
    desk = Desk(2, frozenset({0, 1}), ((0, 0), (1, 0)), (1, 1))
    assert list(desk.rows(3)) == [(1, 1), (2, 1), (3, 2), (5, 3)]
    assert desk.lifetime(4) == 2
    check_wires(desk, 3)
