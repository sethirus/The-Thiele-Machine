"""Compare the forest cut to full play, including delayed record actions."""
from collections import deque

import pytest

from research.uncomputation.decomposition.graphs.forest_clock import clocks


def full_board(h, stock, marks, job, witness):
    # Explicit search retains the root throughout and can lift it repeatedly.
    nodes = range(1, 2**(h+1))
    needs = {v: {2*v, 2*v+1}.intersection(nodes) for v in nodes}

    def moves(state):
        board, money, kept = state
        for v in nodes:
            ready = needs[v] <= board
            if v in board:
                if ready or money:
                    yield -v, (board - {v}, money - int(not ready), kept)
            elif ready and len(board) < stock:
                yield v, (board | {v}, money, kept)
        if job in ("copy", "move") and 1 in board and not kept:
            yield job, (board if job == "copy" else board - {1}, money, True)

    def done(state):
        board, _, kept = state
        if job == "visit":
            return 1 in board
        if job == "clean":
            return board == {1}
        return kept and not board

    start = frozenset(), marks, False
    if witness is not None:
        state = start
        for action in witness:
            state = dict(moves(state))[action]
        assert done(state)

    seen = {start}
    queue = deque([(start, 0)])
    while queue:
        state, cost = queue.popleft()
        if done(state):
            return cost
        for _, nxt in moves(state):
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, cost+1))
    return None


@pytest.mark.parametrize("h,stock,budget", [
    (h, s, m) for h in range(3) for s in range(2**(h+1)+1) for m in range(4)
] + [(3, 5, 0), (3, 5, 1), (3, 6, 0), (3, 6, 2)])
def test_four_clocks(h, stock, budget):
    answers = clocks(h, stock, budget)
    assert set(answers) == {"visit", "clean", "copy", "move"}
    for job, path in answers.items():
        optimum = full_board(h, stock, budget, job, path)
        assert (None if path is None else len(path)) == optimum, job


def test_book_examples():
    for h, s, m, expected in [(1, 3, 0, (3, 5, 6, 7)), (3, 5, 0, (29, None, 58, 59)),
                              (3, 5, 1, (25, 41, 42, 43)), (3, 6, 0, (24, 53, 48, 49))]:
        paths = clocks(h, s, m)
        assert tuple(len(paths[j]) if paths[j] else None
                     for j in ("visit", "clean", "move", "copy")) == expected
