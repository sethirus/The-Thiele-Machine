"""The tree and chain programs as machines with a kept record."""
import itertools
import shutil

import pytest

from research.uncomputation.algebraic import check_kept as check

pytestmark = pytest.mark.per_test_timeout(3600)

BOARDS = list(itertools.product([False, True], repeat=3))
TABLES = [lambda x, y: x and y, lambda x, y: x != y, lambda x, y: True, lambda x, y: not x]
MOVES = ([("add", g) for g in TABLES] + [("flip", False), ("flip", True), ("rot", None)])


def act(move, board):
    kind, arg = move
    a, b, c = board
    if kind == "add":
        return (a != arg(b, c), b, c)
    if kind == "flip":
        return (a != arg, b, c)
    return (b, c, a)


def step(state, move, goal):
    board, kept = state
    if move is None:
        return (board, True) if board == goal else state
    return (act(move, board), kept)


def cost(move):
    return 1 if move is None else 0


@pytest.mark.parametrize("goal", BOARDS)
def test_only_the_priced_move_raises_the_record_and_it_merges(goal):
    """Every state and move of the three-bit worker, by enumeration."""
    states = [(board, kept) for board in BOARDS for kept in (False, True)]
    for move in [None, *MOVES]:
        images = [step(state, move, goal) for state in states]
        for state, image in zip(states, images):
            assert state[1] <= image[1]
            if image[1] > state[1]:
                assert cost(move) == 1
        if move is not None:
            assert len(set(images)) == len(states)
    assert step((goal, False), None, goal) == step((goal, True), None, goal)
    merged = len(states) - len({step(state, None, goal) for state in states})
    assert merged == 1


def test_the_source_states_the_results():
    check.stated(check.source())


@pytest.mark.parametrize("word", ["sorry", "axiom K : False", "native_decide"])
def test_a_source_that_assumes_is_refused(word):
    with pytest.raises(ValueError):
        check.stated(check.source() + "\n-- " + word + "\n")


CHANGES = {
    "free keeping move": ("    | none => 1", "    | none => 0"),
    "wrong chain answer": ("BinaryChain.add false (BinaryChain.value f x is) s)\n    X.Member",
                           "BinaryChain.add false (!BinaryChain.value f x is) s)\n    X.Member"),
    "wrong tree answer": ("let X := machine Op.act (fun b => b == (s.1 ^^ value t, s.2))",
                          "let X := machine Op.act (fun b => b == (s.1 ^^ !value t, s.2))"),
    "a move that erases": ("  | .rot, s => Calls.rot s", "  | .rot, s => (false, s.2)"),
    "record lowered by a move": ("    | some m => (act m s.1, s.2)", "    | some m => (act m s.1, false)"),
}


@pytest.fixture(scope="module")
def built(tmp_path_factory):
    if shutil.which("lake") is None:
        pytest.skip("needs the Lean toolchain")
    tmp = tmp_path_factory.mktemp("kept")
    check.prepare(tmp)
    return tmp


def test_replay(built):
    check.check(built)


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_weakened_source_fails(built, name):
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1, name
    with pytest.raises(RuntimeError):
        check.check(built, text.replace(old, new))
