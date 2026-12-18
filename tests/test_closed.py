"""The closed world first: replay, counts over every small move that do
not use Coq, and changed sources that must not compile."""

from itertools import permutations, product

import pytest

from research.frame import check_closed

pytestmark = pytest.mark.per_test_timeout(3600)


def fan(move):
    return max(move.count(y) for y in set(move))


def test_blank_room_needed_is_the_fan():
    """The least k with a ticket g < k making (move, g) one to one."""
    for n in (1, 2, 3, 4):
        for move in product(range(n), repeat=n):
            least = next(
                k for k in range(1, n + 1)
                if any(len({(move[s], g[s]) for s in range(n)}) == n
                       for g in product(range(k), repeat=n))
            )
            assert least == fan(move)


def test_a_finite_lossless_whole_admits_only_one_to_one_parts():
    """Outside sets of 1 and 2 states.  A bijection of the pairs whose first
    part is the move exists exactly when the move is one to one."""
    for n in (2, 3):
        for k in (1, 2):
            pairs = [(s, e) for s in range(n) for e in range(k)]
            for move in product(range(n), repeat=n):
                found = any(
                    all(image[0] == move[s] for (s, _), image in zip(pairs, order))
                    for order in permutations(pairs)
                )
                assert found == (len(set(move)) == n)


def test_the_source_states_what_the_check_pins():
    check_closed.stated(check_closed.source())
    with pytest.raises(RuntimeError):
        check_closed.stated(check_closed.source().replace(
            "  ax_grows (X:=X) -> lossless -> ~ ax_distinction X starts.",
            "  ax_grows (X:=X) -> ~ ax_distinction X starts."))
    with pytest.raises(RuntimeError):
        check_closed.stated(check_closed.source() + "\nAxiom free : False.\n")


CHANGES = {
    "a closed world that may lose": (
        "  ax_grows (X:=X) -> lossless -> ~ ax_distinction X starts.",
        "  ax_grows (X:=X) -> ~ ax_distinction X starts.",
    ),
    "a finite whole that merges": (
        "  NoDup outs -> (forall p q, h p = h q -> p = q) -> (exists e, In e outs) ->\n"
        "  ax_step_injective X i.",
        "  NoDup outs -> (forall p q, h p = h q -> p = q) -> (exists e, In e outs) ->\n"
        "  ~ ax_step_injective X i.",
    ),
    "less blank room than the merge": (
        "  fan X all eq_dec i <= length outs.",
        "  fan X all eq_dec i < length outs.",
    ),
    "a rise that needs three": (
        "  (forall a b, h (a, e0) = h (b, e0) -> a = b) -> 2 <= length outs.",
        "  (forall a b, h (a, e0) = h (b, e0) -> a = b) -> 3 <= length outs.",
    ),
    "fresh room one ticket short": (
        "(forall s, g s < fan X all eq_dec i) /\\",
        "(forall s, g s < fan X all eq_dec i - 1) /\\",
    ),
    "an outside of two states": (
        "  exists h : St * nat -> St * nat,",
        "  exists h : St * bool -> St * bool,",
    ),
    "a rise with one outside state": (
        "  (forall s i, ax_exits (X:=X) s i -> 2 <= fan X all eq_dec i) /\\",
        "  (forall s i, ax_exits (X:=X) s i -> 3 <= fan X all eq_dec i) /\\",
    ),
}


@pytest.fixture(scope="module")
def kernel(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("closed")
    return tmp, check_closed.prepare(tmp)


def test_replay(kernel, capsys):
    tmp, coqc = kernel
    check_closed.check(tmp, coqc)
    assert capsys.readouterr().out.strip() == check_closed.KEY % len(check_closed.RESULTS)


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(kernel, name):
    tmp, coqc = kernel
    old, new = CHANGES[name]
    text = check_closed.source()
    assert text.count(old) == 1, name
    code, report = check_closed.compile_closed(tmp, coqc, text.replace(old, new))
    assert code != 0, (name, report[-400:])
