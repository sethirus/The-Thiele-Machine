"""Try the finite machines in 92a on every start and every hidden setting."""

from itertools import product

import pytest


def cycle_table(destinations, presses):
    """The blank is 0. Other tickets carry the local row number and time."""
    width = max(destinations.count(y) for y in set(destinations))
    tickets = range(1 + width * presses)
    places = [(lid, x) for lid in ("open", "shut") for x in range(len(destinations))]
    table = {state: state for state in product(places, tickets)}
    for x, y in enumerate(destinations):
        row = destinations[:x].count(y)
        cycle = [(("open", x), 0)]
        cycle.extend((("shut", y), 1 + row * presses + t) for t in range(presses))
        table.update(zip(cycle, cycle[1:] + cycle[:1]))
    return table, tickets


@pytest.mark.parametrize("presses", [0, 1, 2, 4])
def test_every_pointer_rule_on_three_drawers(presses):
    for rule in product(range(3), repeat=3):
        table, tickets = cycle_table(rule, presses)
        assert set(table.values()) == set(table)
        arrivals = {y: set() for y in range(3)}
        for x, y in enumerate(rule):
            state = (("open", x), 0)
            for _ in range(presses):
                state = table[state]
                assert state[0] == ("shut", y)
                arrivals[y].add(state[1])
            assert table[state] == (("open", x), 0)
        for y in range(3):
            resting = (("shut", y), 0)
            assert table[resting] == resting
            arrivals[y].add(resting[1])
            assert len(arrivals[y]) == 1 + presses * rule.count(y)
        assert max(map(len, arrivals.values())) == len(tickets)


@pytest.mark.parametrize("drawers, preserve, reset", [(3, 3, 7), (100, 3, 201)])
def test_printed_two_press_counts(drawers, preserve, reset):
    for rule, count in ((list(range(drawers)), preserve), ([0] * drawers, reset)):
        table, tickets = cycle_table(rule, 2)
        assert len(tickets) == count
        assert set(table.values()) == set(table)
