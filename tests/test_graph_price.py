"""The card and the table of the pebble game on a graph: replay, counts
over small graphs that do not use Coq, and changed sources that must not
compile."""

from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import pytest

from research.frame import check_graph_price as check

pytestmark = pytest.mark.per_test_timeout(3600)

# Predecessor lists. Node 0 and other nodes with no predecessors are sources.
GRAPHS = {
    "chain": {0: [], 1: [0], 2: [1], 3: [2]},
    "tree of height 2": {0: [], 1: [], 2: [], 3: [], 4: [0, 1], 5: [2, 3], 6: [4, 5]},
    "diamond": {0: [], 1: [0], 2: [0], 3: [1, 2]},
    "two sources": {0: [], 1: [], 2: [0, 1]},
}


def covered(preds, board, u):
    return preds[u] == [] or u in board


def ready(preds, board, v):
    return all(covered(preds, board, u) for u in preds[v])


def board_after(preds, sp, board, move):
    kind, v = move
    if kind in ("place", "unplace"):
        if preds[v] and v not in board and ready(preds, board, v) and len(board) < sp:
            return tuple(sorted(board + (v,)))
        if v in board and ready(preds, board, v):
            return tuple(u for u in board if u != v)
        return board
    if v in board and not ready(preds, board, v):
        return tuple(u for u in board if u != v)
    return board


def press(preds, sp, target, state, move):
    board, record = state
    if move == ("commit", None):
        return (board, True) if target in board else state
    return (board_after(preds, sp, board, move), record)


def good_states(preds, sp):
    stored = [v for v in preds if preds[v]]
    for size in range(sp + 1):
        for board in combinations(sorted(stored), size):
            for record in (False, True):
                yield (board, record)


def card(move):
    return 1 if move[0] in ("merge", "commit") else 0


@pytest.mark.parametrize("name", sorted(GRAPHS))
def test_the_table_prices_exactly_the_priced_moves_that_act(name):
    preds = GRAPHS[name]
    moves = [(kind, v) for kind in ("place", "unplace", "merge") for v in preds]
    moves.append(("commit", None))
    for sp in range(0, 4):
        for target in preds:
            states = list(good_states(preds, sp))
            for move in moves:
                images = {}
                two = False
                for s in states:
                    image = press(preds, sp, target, s, move)
                    two = two or (image in images and images[image] != s)
                    images.setdefault(image, s)
                acts = any(press(preds, sp, target, s, move) != s for s in states)
                assert two == (card(move) == 1 and acts), (name, sp, target, move)
                if move[0] == "merge":
                    v = move[1]
                    expected = sp >= 1 and preds[v] != [] and any(preds[u] for u in preds[v])
                    assert acts == expected, (name, sp, v)
                if move[0] == "commit":
                    assert acts == (sp >= 1 and preds[target] != []), (name, sp, target)


def test_the_source_states_what_the_check_pins():
    check.stated(check.source())
    with pytest.raises(RuntimeError):
        check.stated(check.source().replace(
            "  acts Commit <-> 1 <= sp /\\ preds target <> [].",
            "  acts Commit <-> preds target <> []."))
    with pytest.raises(RuntimeError):
        check.stated(check.source() + "\nAxiom free : False.\n")


CHANGES = {
    "every priced move merges": (
        "  (graph_cost x = 0 -> one_to_one x) /\\ (graph_cost x = 1 -> acts x -> two_to_one x).",
        "  (graph_cost x = 0 -> one_to_one x) /\\ (graph_cost x = 1 -> two_to_one x).",
    ),
    "a lift acts with no slot": (
        "  1 <= sp /\\ preds v <> [] /\\ exists u, In u (preds v) /\\ preds u <> [].",
        "  preds v <> [] /\\ exists u, In u (preds v) /\\ preds u <> [].",
    ),
    "a lift acts over sources": (
        "  1 <= sp /\\ preds v <> [] /\\ exists u, In u (preds v) /\\ preds u <> [].",
        "  1 <= sp /\\ preds v <> [].",
    ),
    "commit acts on a source": (
        "  acts Commit <-> 1 <= sp /\\ preds target <> [].",
        "  acts Commit <-> 1 <= sp.",
    ),
}


@pytest.fixture(scope="module")
def room():
    with TemporaryDirectory(prefix="graph-price-") as directory:
        tmp = Path(directory)
        coqc = check.check(tmp)
        yield tmp, coqc


def test_the_replay_passes(room):
    assert (room[0] / "GraphPrice.vo").exists()


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(room, name):
    tmp, coqc = room
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1
    code, _ = check.compile_text(tmp, coqc, text.replace(old, new))
    assert code != 0
