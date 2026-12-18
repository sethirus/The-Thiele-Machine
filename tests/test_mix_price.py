"""The card and the table of the register game: replay, a count over
small boards that does not use Coq, and changed sources that must not
compile."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import pytest

from research.frame import check_mix_price as check

pytestmark = pytest.mark.per_test_timeout(3600)

BITS = 3  # register values 0..7; e(k) = 2**k for k = 0, 1, 2


def e(k):
    return 1 << k


def upd(i, f, regs):
    return tuple(f(r) if j == i else r for j, r in enumerate(regs))


def board(regs, move):
    kind = move[0]
    if kind == "first":
        return upd(move[1], lambda r: r ^ e(1), regs)
    if kind == "next":
        _, i, k = move
        others = [r for j, r in enumerate(regs) if j != i]
        if k >= 2 and e(k - 1) in others:
            return upd(i, lambda r: r ^ e(k), regs)
        return regs
    if kind == "add":
        _, i, j = move
        if i == j:
            return regs
        add = regs[j] if j < len(regs) else 0
        return upd(i, lambda r: r ^ add, regs)
    if kind == "erase":
        return upd(move[1], lambda r: 0, regs)
    return regs


def press(target, state, move):
    regs, kept = state
    if move == ("keep",):
        return (regs, True) if e(target) in regs else state
    return (board(regs, move), kept)


def card(move):
    return 1 if move[0] in ("erase", "keep") else 0


def moves(n):
    reach = range(n + 1)
    yield from (("first", i) for i in reach)
    yield from (("next", i, k) for i in reach for k in range(BITS))
    yield from (("add", i, j) for i in reach for j in reach)
    yield from (("erase", i) for i in reach)
    yield ("keep",)


@pytest.mark.parametrize("n", [0, 1, 2])
@pytest.mark.parametrize("target", [1, 2])
def test_a_move_merges_exactly_when_it_is_charged(n, target):
    states = [(regs, kept) for regs in product(range(1 << BITS), repeat=n)
              for kept in (False, True)]
    for move in moves(n):
        images = {}
        merges = False
        for s in states:
            image = press(target, s, move)
            merges = merges or (image in images and images[image] != s)
            images.setdefault(image, s)
        if move[0] == "erase":
            assert merges == (move[1] < n), (n, move)
        elif move[0] == "keep":
            assert merges == (n >= 1), (n, target)
        else:
            assert not merges and card(move) == 0, (n, move)


def test_the_source_states_what_the_check_pins():
    check.stated(check.source())
    with pytest.raises(RuntimeError):
        check.stated(check.source().replace(
            "  merges_on (fun R => length R = n) Keep <-> 1 <= n.",
            "  merges_on (fun R => length R = n) Keep <-> True."))
    with pytest.raises(RuntimeError):
        check.stated(check.source() + "\nAxiom free : False.\n")


CHANGES = {
    "a free move merges": (
        "  merges_on (fun _ => True) x <-> mix_cost x = 1.",
        "  merges_on (fun _ => True) x <-> mix_cost x = 0.",
    ),
    "erase merges beyond the registers": (
        "  merges_on (fun R => length R = n) (Erase i) <-> i < n.",
        "  merges_on (fun R => length R = n) (Erase i) <-> i <= n.",
    ),
    "keep merges with no register": (
        "  merges_on (fun R => length R = n) Keep <-> 1 <= n.",
        "  merges_on (fun R => length R = n) Keep <-> 0 <= n.",
    ),
}


@pytest.fixture(scope="module")
def room():
    with TemporaryDirectory(prefix="mix-price-") as directory:
        tmp = Path(directory)
        coqc = check.check(tmp)
        yield tmp, coqc


def test_the_replay_passes(room):
    assert (room[0] / "MixPrice.vo").exists()


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(room, name):
    tmp, coqc = room
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1
    code, _ = check.compile_text(tmp, coqc, text.replace(old, new))
    assert code != 0
