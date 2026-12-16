"""Independently execute the 473 moves without using Coq's board functions."""
from pathlib import Path

CHECKED = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_clock_tools/checked"


def walk(moves, stock):
    board = set()
    for v in moves:
        assert 0 <= v < 127
        if v < 63:
            assert {2*v+1, 2*v+2} <= board
        board ^= {v}
        assert len(board) <= stock
        yield board.copy()


def test_one_peak():
    source = (CHECKED / "NoSlack.v").read_text()
    numbers = source.split("Definition outward : list nat := [")[1].split("].")[0]
    outward = list(map(int, numbers.split(";")))
    assert len(outward) == 235 and outward[207:209] == [26, 53]
    states = list(walk(outward, 18))
    assert [i+1 for i, s in enumerate(states) if len(s) == 18] == [208]
    assert {1, 2} <= states[-1] and 0 not in states[-1] and len(states[-1]) == 17
    inside = outward[:207] + [109] + outward[207:209] + [109] + outward[209:]
    assert list(walk(inside, 17))[-1] == states[-1]
    trip = outward + [0] + inside[::-1]
    assert len(trip) == 473 and list(walk(trip, 18))[-1] == {0}
    # The lower bounds alone imply this comparison for every possible
    # optimum at stock 17, without using the C++ relaxation.
    assert (4 * 127 - 1 - 2 * 17 + 4) + (4 * 127 - 1 - 2 * 19) == 2 * len(trip)


def test_five_loans():
    source = (CHECKED / "Loan17.v").read_text()
    numbers = source.split("Definition base : list nat := [")[1].split("].")[0]
    moves = list(map(int, numbers.split(";")))
    assert len(moves) == 236
    # Positions in the original trace, independent of the nested Coq insertions.
    def insert(extra):
        return [v for i, m in enumerate(moves) for v in [*extra.get(i, ()), m]]

    outside = insert({101: [118], 113: [118]})
    inside = insert({72: [102], 84: [102], 100: [118], 101: [117],
                     113: [118, 117], 208: [126], 212: [126]})
    front = list(walk(outside, 17))[-1]
    assert front == list(walk(inside, 16))[-1] and len(front) == 16
    trip = outside + [0] + inside[::-1]
    assert len(trip) == 483 and list(walk(trip, 17))[-1] == {0}
