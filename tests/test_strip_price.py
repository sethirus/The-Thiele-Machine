"""The strip game's card against its table: a count over small boards, the
replay, and changed sources that must not compile."""

from collections import Counter
from itertools import combinations

import pytest

from research.frame import check_strip_price

pytestmark = pytest.mark.per_test_timeout(3600)


def held(k, c):
    return k == 1 or k - 1 in c


def flip(sp, k, c):
    if k >= 1 and k not in c and held(k, c) and len(c) < sp:
        return c | {k}
    if k in c and held(k, c):
        return c - {k}
    return c


def lift(k, c):
    return c - {k} if k in c and k >= 2 and k - 1 not in c else c


def states(sp, last):
    """Every good board on squares 1..last, with the record open or kept."""
    return [(frozenset(c), r)
            for size in range(min(sp, last) + 1)
            for c in combinations(range(1, last + 1), size)
            for r in (False, True)]


def moves(sp, answer, last):
    """Every move as (name, price on the card, map on states)."""
    for k in range(last + 1):
        yield ("flip", k), 0, lambda s, k=k: (flip(sp, k, s[0]), s[1])
        yield ("lift", k), 1, lambda s, k=k: (lift(k, s[0]), s[1])
    yield ("commit", answer), 1, lambda s: (s[0], True) if answer in s[0] else s


def test_the_card_is_the_table_on_every_small_strip():
    """Independent of Coq: slots 0 to 3, squares up to 5, every answer square."""
    seen = merging = idle = 0
    for sp in range(4):
        for last in range(1, 6):
            every = states(sp, last)
            for answer in range(last + 1):
                for (kind, k), price, press in moves(sp, answer, last):
                    seen += 1
                    fibres = Counter(press(s) for s in every)
                    assert set(fibres) <= set(every)  # good boards stay good
                    most = max(fibres.values())
                    acts = any(press(s) != s for s in every)
                    assert (most >= 2) == (price == 1 and acts)
                    assert most <= 2
                    if kind == "lift":
                        assert acts == (sp >= 1 and k >= 2)
                    if kind == "commit":
                        assert acts == (sp >= 1 and k >= 1)
                    merging += most == 2
                    idle += price == 1 and not acts
    assert seen > 500 and merging > 100 and idle > 50


def reached(sp, last):
    """Every board a play from the empty board meets, on squares 1..last."""
    seen, todo = {frozenset()}, [frozenset()]
    while todo:
        c = todo.pop()
        for k in range(1, last + 1):
            for after in (flip(sp, k, c), lift(k, c)):
                if after not in seen:
                    seen.add(after)
                    todo.append(after)
    return seen


def test_which_paid_lifts_act_on_boards_met_in_play():
    """Independent of Coq.  The Coq file shows the merging pair among good
    boards.  Here the boards are the ones a play reaches."""
    for last in range(1, 7):
        boards = reached(1, last)
        assert boards == {frozenset(), frozenset({1})}
        assert all(lift(k, c) == c for c in boards for k in range(last + 1))
    for sp in (2, 3, 4):
        for last in range(2, 7):
            boards = reached(sp, last)
            for k in range(2, last + 1):
                assert any(lift(k, c) != c for c in boards)


def test_off_the_good_boards_a_free_move_merges():
    """The board [1; 1] lists a square twice.  A flip of 1 clears it, as it clears [1]."""
    def flip_list(sp, k, c):
        if k >= 1 and k not in c and held(k, c) and len(c) < sp:
            return sorted(c + [k])
        if k in c and held(k, c):
            return [x for x in c if x != k]
        return c

    for sp in range(5):
        assert flip_list(sp, 1, [1, 1]) == flip_list(sp, 1, [1]) == []


def test_the_source_states_what_the_check_pins():
    check_strip_price.stated(check_strip_price.source())
    with pytest.raises(RuntimeError):
        check_strip_price.stated(check_strip_price.source().replace(
            "(card x = 1 -> acts x -> two_to_one x).", "(card x = 1 -> acts x -> True)."))
    with pytest.raises(RuntimeError):
        check_strip_price.stated(check_strip_price.source().replace(
            "press s x = press t x -> s = t.", "press s x = press t x -> True."))
    with pytest.raises(RuntimeError):
        check_strip_price.stated(check_strip_price.source() + "\nAxiom free : False.\n")
    with pytest.raises(RuntimeError):
        check_strip_price.stated(check_strip_price.source().replace(
            "Print Assumptions a_paid_lift_merges.\n", ""))


CHANGES = {
    "a free move one to one on every list": (
        "  good sp a -> good sp b -> flip sp k a = flip sp k b -> a = b.",
        "  flip sp k a = flip sp k b -> a = b.",
    ),
    "a paid lift that is one to one": (
        "  a = b \\/ (In k b /\\ a = del k b) \\/ (In k a /\\ b = del k a).",
        "  a = b.",
    ),
    "a paid lift of square one that merges": (
        "Theorem a_paid_lift_merges k : 1 <= sp -> 2 <= k ->",
        "Theorem a_paid_lift_merges k : 1 <= sp -> 1 <= k ->",
    ),
    "a paid lift that merges with no slots": (
        "Theorem a_paid_lift_merges k : 1 <= sp -> 2 <= k ->",
        "Theorem a_paid_lift_merges k : 0 <= sp -> 2 <= k ->",
    ),
    "three boards sent to one": (
        "  a = b \\/ b = c \\/ a = c.",
        "  a = b \\/ b = c.",
    ),
    "a priced move that merges without acting": (
        "(card x = 1 -> acts x -> two_to_one x).",
        "(card x = 1 -> two_to_one x).",
    ),
    "a priced move that is one to one": (
        "  (card x = 0 -> one_to_one x) /\\",
        "  (card x = 1 -> one_to_one x) /\\",
    ),
    "every priced move sends two states to one": (
        "  two_to_one x <-> card x = 1 /\\ acts x.",
        "  two_to_one x <-> card x = 1.",
    ),
    "an idle lift of square two": (
        "Theorem the_card_charges_an_idle_lift k : k < 2 ->",
        "Theorem the_card_charges_an_idle_lift k : k < 3 ->",
    ),
    "a commit that acts on answer square zero": (
        "  acts Commit <-> 1 <= sp /\\ 1 <= N.",
        "  acts Commit <-> 1 <= sp.",
    ),
}


@pytest.fixture(scope="module")
def strip(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("strip_price")
    return tmp, check_strip_price.prepare(tmp)


def test_replay(strip, capsys):
    tmp, coqc = strip
    check_strip_price.check(tmp, coqc)
    assert capsys.readouterr().out.strip() == (
        check_strip_price.KEY % len(check_strip_price.RESULTS))


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(strip, name):
    tmp, coqc = strip
    old, new = CHANGES[name]
    text = check_strip_price.source()
    assert text.count(old) == 1, name
    code, report = check_strip_price.compile_price(tmp, coqc, text.replace(old, new))
    assert code != 0, (name, report[-400:])
