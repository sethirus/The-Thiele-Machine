"""Registers that hold chain values whole: a search over every program on
small machines, the replay, and changed sources that must not compile."""

from collections import deque

import pytest

from research.frame import check_opaque_registers

pytestmark = pytest.mark.per_test_timeout(3600)

INPUT = "input"
FREE = ("step", "unstep", "copy", "uncopy", "swap")


def get(rs, j):
    return rs[j] if j < len(rs) else 0


def put(rs, j, v):
    return rs[:j] + (v,) + rs[j + 1:] if j < len(rs) else rs


def press(rs, move):
    """One move on a tuple of registers.  0 is blank, k is the value at index k."""
    kind, a, b = move
    if kind in ("step", "unstep"):
        ready = a == INPUT or get(rs, a) != 0
        index = 0 if a == INPUT else get(rs, a)
        if kind == "step":
            return put(rs, b, index + 1) if ready and get(rs, b) == 0 else rs
        return put(rs, b, 0) if ready and get(rs, b) == index + 1 else rs
    if kind == "copy":
        return put(rs, b, get(rs, a)) if get(rs, a) != 0 and get(rs, b) == 0 else rs
    if kind == "uncopy":
        same = a != b and get(rs, b) != 0 and get(rs, a) == get(rs, b)
        return put(rs, b, 0) if same else rs
    if kind == "swap":
        if a < len(rs) and b < len(rs):
            return put(put(rs, b, get(rs, a)), a, get(rs, b))
        return rs
    assert kind == "wipe"
    return put(rs, b, 0)


def moves(size):
    """Every move on `size` registers, and on one register that is not there."""
    places = range(size + 1)
    for b in places:
        for a in (INPUT, *places):
            yield ("step", a, b)
            yield ("unstep", a, b)
        for a in places:
            yield ("copy", a, b)
            yield ("uncopy", a, b)
            yield ("swap", a, b)
        yield ("wipe", None, b)


def board(rs):
    return frozenset(v for v in rs if v != 0)


def penny_move(slots, before, after):
    """Name the penny move between two boards, or None when there is none."""
    if after == before:
        return "same"
    gained, lost = after - before, before - after
    if len(gained) == 1 and not lost:
        (k,) = gained
        if k >= 1 and (k == 1 or k - 1 in before) and len(before) < slots:
            return "place"
    if len(lost) == 1 and not gained:
        (k,) = lost
        if k == 1 or k - 1 in before:
            return "unplace"
        if k >= 2:
            return "lift"
    return None


def wall(size, wipes):
    return 2 ** size - 1 + wipes * 2 ** (size - 2)


def reach(size, wipes, cap):
    """The largest index held with at most 0, 1, ..., `wipes` wipes.

    Every program is followed from the blank registers, cheapest first.
    A program is cut off when it would hold an index above `cap`.  An
    index is made one step at a time, so a program that passes a wall
    below `cap` holds the index just above that wall before it is cut
    off."""
    start = (0,) * size
    cost = {start: 0}
    todo = deque([(start, 0)])
    first = {}
    every = list(moves(size))
    while todo:
        rs, paid = todo.popleft()
        if paid > cost[rs]:
            continue
        for v in rs:
            if v and paid < first.get(v, wipes + 1):
                first[v] = paid
        for move in every:
            after = press(rs, move)
            step = penny_move(size, board(rs), board(after))
            if move[0] in FREE:
                assert step in ("same", "place", "unplace"), (rs, move)
                price = 0
            else:
                assert step in ("same", "unplace", "lift"), (rs, move)
                price = 1
            assert len(after) == size
            if max(after) > cap or paid + price > wipes:
                continue
            if paid + price < cost.get(after, wipes + 1):
                cost[after] = paid + price
                if price:
                    todo.append((after, paid + price))
                else:
                    todo.appendleft((after, paid + price))
    return [max(v for v, paid in first.items() if paid <= m) for m in range(wipes + 1)]


@pytest.mark.parametrize("size, wipes", [(2, 3), (3, 3), (4, 2)])
def test_every_program_stops_at_the_penny_wall(size, wipes):
    """Independent of Coq.  The reach is the wall at each count of wipes.
    Each move met is also checked against the penny game: a free move is
    no penny move or one free penny move, and a wipe is no penny move, a
    free lift or a paid lift."""
    walls = [wall(size, m) for m in range(wipes + 1)]
    assert reach(size, wipes, walls[-1] + 3) == walls


def test_one_register_holds_only_the_first_value():
    """Independent of Coq.  One register, any number of wipes up to 3."""
    assert reach(1, 3, 4) == [1, 1, 1, 1]


def test_a_move_that_fails_changes_nothing():
    """Independent of Coq.  The conditions of the moves, one case each."""
    assert press((0, 0), ("step", INPUT, 0)) == (1, 0)
    assert press((1, 0), ("step", 0, 1)) == (1, 2)
    assert press((1, 2), ("step", 0, 1)) == (1, 2)       # the target is not blank
    assert press((0, 0), ("step", 1, 0)) == (0, 0)       # the source is blank
    assert press((1, 2), ("unstep", 0, 1)) == (1, 0)
    assert press((0, 2), ("unstep", INPUT, 1)) == (0, 2)  # 2 is not one step from the input
    assert press((0, 2), ("unstep", 0, 1)) == (0, 2)     # the source is gone
    assert press((1, 0), ("unstep", INPUT, 0)) == (0, 0)
    assert press((3, 0), ("copy", 0, 1)) == (3, 3)
    assert press((3, 3), ("uncopy", 0, 1)) == (3, 0)
    assert press((3, 0), ("uncopy", 0, 0)) == (3, 0)     # a register is not its own twin
    assert press((3, 4), ("uncopy", 0, 1)) == (3, 4)
    assert press((3, 4), ("swap", 0, 1)) == (4, 3)
    assert press((3, 4), ("swap", 2, 1)) == (3, 4)       # register 2 is not there
    assert press((3, 4), ("wipe", None, 1)) == (3, 0)
    assert press((3, 4), ("wipe", None, 2)) == (3, 4)


def test_the_source_states_what_the_check_pins():
    check_opaque_registers.stated(check_opaque_registers.source())
    with pytest.raises(RuntimeError):
        check_opaque_registers.stated(check_opaque_registers.source().replace(
            "2 <= sp -> bill ms <= M ->", "2 <= sp -> bill ms <= M -> M = 0 ->"))
    with pytest.raises(RuntimeError):
        check_opaque_registers.stated(check_opaque_registers.source().replace(
            "  | Wipe j => put j 0 rs\n", "  | Wipe j => rs\n"))
    with pytest.raises(RuntimeError):
        check_opaque_registers.stated(check_opaque_registers.source().replace(
            "match m with Wipe _ => 1 | _ => 0 end.", "match m with Wipe _ => 2 | _ => 0 end."))
    with pytest.raises(RuntimeError):
        check_opaque_registers.stated(
            check_opaque_registers.source() + "\nAxiom free : False.\n")
    with pytest.raises(RuntimeError):
        check_opaque_registers.stated(check_opaque_registers.source().replace(
            "Print Assumptions opaque_registers_stay_under_the_penny_wall.\n", ""))


CHANGES = {
    "a wall that holds whatever the wipes": (
        "  2 <= sp -> bill ms <= M ->\n",
        "  2 <= sp ->\n",
    ),
    "a wall one index lower": (
        "  get j (run (blank sp) ms) <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).",
        "  get j (run (blank sp) ms) <= 2 ^ sp - 2 + M * 2 ^ (sp - 2).",
    ),
    "the wall formula with one register": (
        "  2 <= sp -> bill (pre ++ post) <= M ->",
        "  1 <= sp -> bill (pre ++ post) <= M ->",
    ),
    "a wipe that is free": (
        "  match m with Wipe _ => 1 | _ => 0 end.",
        "  match m with Wipe _ => 0 | _ => 0 end.",
    ),
    "a register that is its own twin": (
        "      if negb (i =? j) && negb (get j rs =? 0) && (get i rs =? get j rs)\n",
        "      if negb (get j rs =? 0) && (get i rs =? get j rs)\n",
    ),
    "a swap with a register that is not there": (
        "      if (i <? length rs) && (j <? length rs)\n",
        "      if true\n",
    ),
    "a step that needs no source": (
        "      if ready s rs && (get j rs =? 0) then put j (S (index s rs)) rs else rs\n",
        "      if (get j rs =? 0) then put j (S (index s rs)) rs else rs\n",
    ),
    "a wipe that is never a paid lift": (
        "  mstep (length rs) (board rs) (Unplace (get j rs)) (board (press rs (Wipe j))) 0 \\/\n"
        "  mstep (length rs) (board rs) (Merge (get j rs)) (board (press rs (Wipe j))) 1.",
        "  mstep (length rs) (board rs) (Unplace (get j rs)) (board (press rs (Wipe j))) 0.",
    ),
    "a play that pays less than the wipes": (
        "  play (length rs) (board rs) pms B (board (run rs ms)) /\\ B <= bill ms /\\",
        "  play (length rs) (board rs) pms B (board (run rs ms)) /\\ B < bill ms /\\",
    ),
    "a board with one slot fewer": (
        "Theorem the_board_is_good rs : good (length rs) (board rs).",
        "Theorem the_board_is_good rs : good (length rs - 1) (board rs).",
    ),
    "one register that holds the second value": (
        "  get j (run (blank 1) ms) <= 1.",
        "  get j (run (blank 1) ms) <= 0.",
    ),
    "the wall reached with one register": (
        "Theorem opaque_registers_reach_the_penny_wall sp M : 2 <= sp ->",
        "Theorem opaque_registers_reach_the_penny_wall sp M : 1 <= sp ->",
    ),
    "the wall passed by one index": (
        "    get j (run (blank sp) ms) = 2 ^ sp - 1 + M * 2 ^ (sp - 2).",
        "    get j (run (blank sp) ms) = 2 ^ sp + M * 2 ^ (sp - 2).",
    ),
}


@pytest.fixture(scope="module")
def game(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("opaque_registers")
    return tmp, check_opaque_registers.prepare(tmp)


def test_replay(game, capsys):
    tmp, coqc = game
    check_opaque_registers.check(tmp, coqc)
    assert capsys.readouterr().out.strip() == (
        check_opaque_registers.KEY % len(check_opaque_registers.RESULTS))


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(game, name):
    tmp, coqc = game
    old, new = CHANGES[name]
    text = check_opaque_registers.source()
    assert text.count(old) == 1, name
    code, report = check_opaque_registers.compile_registers(tmp, coqc, text.replace(old, new))
    assert code != 0, (name, report[-400:])
