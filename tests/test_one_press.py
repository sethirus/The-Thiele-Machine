"""One press of the room law: replay, a count without Lean, and changed
sources that must not compile."""

from itertools import product
from math import ceil

import pytest

from research.frame import check_one_press as check

pytestmark = pytest.mark.per_test_timeout(1800)


def need_after_one_press(move, k):
    """The room law's need after one press, started from every state."""
    n = len(move)
    return [max(1, ceil(sum(1 for x in range(n) if move[x] == y) / k)) for y in range(n)]


def test_one_row_suffices_exactly_when_the_fan_fits():
    for n in (1, 2, 3, 4):
        for move in product(range(n), repeat=n):
            fan = max(move.count(y) for y in range(n))
            for k in (1, 2, 3, 4):
                assert (max(need_after_one_press(move, k)) <= 1) == (fan <= k)


def test_the_source_states_what_the_check_pins():
    check.stated(check.source())
    with pytest.raises(RuntimeError):
        check.stated(check.source() + "\naxiom free : False\n")


CHANGES = {
    "a looser count": (
        "      ∀ a y, (univ.filter fun x => f a x = y).card ≤ k a := by",
        "      ∀ a y, (univ.filter fun x => f a x = y).card ≤ k a + 1 := by",
    ),
    "a tighter count": (
        "      ∀ a y, (univ.filter fun x => f a x = y).card ≤ k a := by",
        "      ∀ a y, (univ.filter fun x => f a x = y).card < k a := by",
    ),
}


@pytest.fixture(scope="module")
def room(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("one-press")
    check.prepare(tmp)
    return tmp


def test_the_replay_passes(room):
    check.check(room)


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(room, name):
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1
    code, _ = check.compile_text(room, text.replace(old, new))
    assert code != 0
