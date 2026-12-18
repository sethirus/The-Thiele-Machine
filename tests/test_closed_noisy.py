"""The closed world with and without noise: replay, a count over small
moves that does not use Coq, and changed sources that must not compile."""

from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import pytest

from research.frame import check_closed_noisy as check

pytestmark = pytest.mark.per_test_timeout(3600)


def test_one_to_one_moves_are_exactly_the_tables_that_keep_even():
    """For every move on up to four states, the 0/1 table's columns all
    sum to one exactly when the move is one to one."""
    for n in (1, 2, 3, 4):
        for move in product(range(n), repeat=n):
            columns = [sum(1 for s in range(n) if move[s] == t) for t in range(n)]
            assert (columns == [1] * n) == (len(set(move)) == n)


def test_a_table_that_keeps_even_never_enters_a_closed_part():
    """Small doubly stochastic tables in thirds on three states: whenever
    a part is never left, nothing outside it moves in."""
    thirds = [Fraction(k, 3) for k in range(4)]
    seen = 0
    for row0 in product(thirds, repeat=3):
        for row1 in product(thirds, repeat=3):
            if sum(row0) != 1 or sum(row1) != 1:
                continue
            row2 = tuple(1 - row0[j] - row1[j] for j in range(3))
            if min(row2) < 0 or sum(row2) != 1:
                continue
            table = (row0, row1, row2)
            for mask in range(1, 7):
                part = [i for i in range(3) if mask >> i & 1]
                rest = [i for i in range(3) if i not in part]
                if all(table[i][j] == 0 for i in part for j in rest):
                    seen += 1
                    assert all(table[o][y] == 0 for o in rest for y in part)
    assert seen > 0


def test_without_the_column_condition_a_closed_part_is_entered():
    """The two weakened sources below are false: a table whose rows sum to
    one, which never leaves state 0, moves state 1 into it."""
    table = ((1, 0), (1, 0))
    assert all(sum(row) == 1 for row in table)
    assert table[0][1] == 0 and table[1][0] == 1
    assert [sum(table[i][j] for i in range(2)) for j in range(2)] == [2, 0]


def test_the_source_states_what_the_check_pins():
    check.stated(check.source())
    with pytest.raises(RuntimeError):
        check.stated(check.source().replace(
            "  ax_step_injective X i -> keeps_even (table i).",
            "  keeps_even (table i)."))
    with pytest.raises(RuntimeError):
        check.stated(check.source() + "\nAxiom free : False.\n")


CHANGES = {
    "any move keeps the even spread": (
        "Theorem a_lossless_move_keeps_even (finite : ax_finite X all) (i : I) :\n"
        "  ax_step_injective X i -> keeps_even (table i).",
        "Theorem a_lossless_move_keeps_even (finite : ax_finite X all) (i : I) :\n"
        "  keeps_even (table i).",
    ),
    "a merging move cannot raise": (
        "  ax_grows (X:=X) -> ax_step_injective X i -> ~ ax_exits s i.",
        "  ax_grows (X:=X) -> ~ ax_exits s i.",
    ),
    "a reading that may fall": (
        "  ax_grows (X:=X) -> (forall i, ax_step_injective X i) -> ~ ax_distinction X starts.",
        "  (forall i, ax_step_injective X i) -> ~ ax_distinction X starts.",
    ),
    "columns that need not sum to one": (
        "  (cols : forall j, rsum (Y ++ N) (fun i => T i j) = 1)\n",
        "  (cols : forall j, 0 <= rsum (Y ++ N) (fun i => T i j))\n",
    ),
    "a part that may be left": (
        "  (closed : forall i j, In i Y -> In j N -> T i j = 0) :\n",
        "  (closed : forall i j, In i Y -> In j N -> 0 <= T i j) :\n",
    ),
}


@pytest.fixture(scope="module")
def room():
    with TemporaryDirectory(prefix="closed-noisy-") as directory:
        tmp = Path(directory)
        check.check(tmp)
        yield tmp


def test_the_replay_passes(room):
    assert (room / "ClosedNoisy.vo").exists()


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(room, name):
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1
    code, _ = check.compile_text(room, text.replace(old, new))
    assert code != 0
