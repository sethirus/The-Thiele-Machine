"""The room rule of row 92d, fed the strip game's own table."""

from pathlib import Path

import pytest

from research.frame import strip_law as law

pytestmark = pytest.mark.per_test_timeout(600)


@pytest.fixture(scope="module")
def cases():
    return {2: law.measure(2, 3), 3: law.measure(3, 3)}


def test_the_search_finds_the_wall(cases):
    for slots, case in cases.items():
        assert case["reach"] == case["wall"]
    assert cases[2]["wall"] == [3, 4, 5, 6]
    assert cases[3]["wall"] == [7, 9, 11, 13]


def test_free_moves_lose_nothing_and_a_paid_lift_merges_two(cases):
    for case in cases.values():
        assert case["arrivals"] == {law.FREE: 1, law.PAID: 2}


def test_the_table_is_the_coq_table():
    text = (Path(law.__file__).parent / "RootStrip.v").read_text(encoding="utf-8")
    for piece in (
        "(1 <=? k) && negb (memb k c) && pred_held k c && (length c <? sp)",
        "memb k c && pred_held k c",
        "memb k c && (2 <=? k) && negb (memb (k - 1) c)",
    ):
        assert piece in text
    empty = frozenset()
    assert law.flip(1, empty, 2) == {1}
    assert law.flip(2, empty, 2) == empty
    assert law.flip(3, frozenset({1, 2}), 2) == {1, 2}
    assert law.flip(2, frozenset({1, 2}), 2) == {1}
    assert law.wipe(2, frozenset({2})) == empty
    assert law.wipe(2, frozenset({1, 2})) == {1, 2}
    assert law.wipe(1, frozenset({1})) == {1}


def test_the_room_rule_gives_the_same_numbers_for_every_slot_count(cases):
    for case in cases.values():
        assert case["no loss"] == law.NO_LOSS_12
        assert set(case["one bit"]) == {1}
        assert set(case["one bit, every start"]) == {1}


def test_the_rule_does_not_return_the_wall(cases):
    assert not law.verdict(cases)


def test_the_verdict_can_come_out_the_other_way(cases):
    moved = {
        2: dict(cases[2]),
        3: dict(cases[3], **{"no loss": [1, 2, 3]}),
    }
    assert law.verdict(moved)


def test_the_growth_rule_reads_the_same_table():
    """Row 92j on the strip: free moves need no room, paid lifts need more forever."""
    for slots, squares in ((2, 6), (3, 7)):
        assert law.growth_class(slots, squares, paid=False) == (0, 0)
        degree, marks = law.growth_class(slots, squares)
        assert degree is None and marks > 0

