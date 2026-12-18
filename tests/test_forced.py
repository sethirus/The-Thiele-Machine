"""The price a table forces: replay, a count over every small machine, and
changed sources that must not compile."""

from itertools import product
from pathlib import Path

import pytest

from research.frame import check_forced, check_root

pytestmark = pytest.mark.per_test_timeout(1800)


def machines(n, k):
    """Every machine on n states with k moves and a reading in 0..n-1."""
    for table in product(range(n), repeat=n * k):
        step = [table[s * k:(s + 1) * k] for s in range(n)]
        for reading in product(range(n), repeat=n):
            yield step, reading


def merges(step, n, i):
    return len({step[s][i] for s in range(n)}) < n


def test_on_every_small_machine_a_rising_move_merges():
    """Independent of Coq: all machines with up to 3 states and 2 moves."""
    seen = rising = 0
    for n, k in ((1, 1), (2, 1), (2, 2), (3, 1), (3, 2)):
        for step, reading in machines(n, k):
            if not all(reading[s] <= reading[t] for s, row in enumerate(step) for t in row):
                continue
            seen += 1
            for i in range(k):
                if any(reading[s] < reading[step[s][i]] for s in range(n)):
                    rising += 1
                    assert merges(step, n, i)
    assert seen > 1000 and rising > 100


def test_the_toll_alone_leaves_some_merges_free():
    """A two-move machine whose second move merges and raises nothing."""
    step = [(2, 0), (3, 0), (2, 2), (3, 2)]  # states (record, scratch) as 2r + s
    reading = [0, 0, 1, 1]
    assert all(reading[s] <= reading[t] for s, row in enumerate(step) for t in row)
    assert merges(step, 4, 1)
    assert not any(reading[s] < reading[step[s][1]] for s in range(4))


def test_the_source_states_what_the_check_pins():
    check_forced.stated(check_forced.source())
    with pytest.raises(RuntimeError):
        check_forced.stated(check_forced.source().replace(
            "if merges i then 1 else 0", "if merges i then 0 else 0"))
    with pytest.raises(RuntimeError):
        check_forced.stated(check_forced.source() + "\nAxiom free : False.\n")


CHANGES = {
    "a price of nothing": (
        "Definition forced_cost (i : In') : nat := if merges i then 1 else 0.",
        "Definition forced_cost (i : In') : nat := 0.",
    ),
    "a rise that may merge": (
        "ax_grows (X:=X) -> ax_step_injective X i -> ax_exits (X:=X) s i ->\n"
        "  forall a b, a < b -> press i a s <> press i b s.",
        "ax_grows (X:=X) -> ax_exits (X:=X) s i ->\n"
        "  forall a b, a < b -> press i a s <> press i b s.",
    ),
    "a price strictly under every card": (
        "  forall i, forced_cost i <= c i.",
        "  forall i, forced_cost i < c i.",
    ),
    "a point that can be asked again": (
        "  | d => d\n  end.\n\nDefinition answered",
        "  | d => blank\n  end.\n\nDefinition answered",
    ),
    "a wipe that loses nothing": (
        "  | wipe => (fst s, false)",
        "  | wipe => (fst s, snd s)",
    ),
    "one ticket short": (
        "(exists g, covers i k g) <-> fan i <= k.",
        "(exists g, covers i k g) <-> fan i <= S k.",
    ),
    "tickets that need not tell the start": (
        "(forall s, g s < k) /\\ forall a b, step a i = step b i -> g a = g b -> a = b.",
        "(forall s, g s < k) /\\ forall a b, step a i = step b i -> g a = g b -> True.",
    ),
    "a stop that can be undone": (
        "Hypothesis stays : forall s i, stopped s = true -> stopped (go s i) = true.",
        "Hypothesis stays : forall s i, stopped s = true -> stopped s = true.",
    ),
    "a machine that never stops": (
        "starts s /\\ stopped s = false /\\ stopped (ax_run (X:=stopping) tr s) = true.",
        "starts s /\\ stopped s = false.",
    ),
    "a fresh start one ticket short": (
        "((exists g, covers i k g) <-> length all <= k).",
        "((exists g, covers i k g) <-> length all <= S k).",
    ),
    "every question settles": (
        "ax_distinction X starts <-> exists a, ax_distinction (ax_view X a) starts.",
        "ax_distinction X starts <-> forall a, ax_distinction (ax_view X a) starts.",
    ),
    "a machine with no point": (
        "   exists a, ax_thiele (forced (ax_view X a) all eq_dec) starts).",
        "   True).",
    ),
    "a halt that need not stay put": (
        "Hypothesis put : forall s i, halted s = true -> go s i = s.",
        "Hypothesis put : forall s i, halted s = true -> halted (go s i) = true.",
    ),
    "a clock that stands still": (
        "(fun n _ => S n)", "(fun n _ => n)",
    ),
}


@pytest.fixture(scope="module")
def kernel(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("forced")
    return tmp, check_root.prepare(tmp)


def test_replay(kernel, capsys):
    tmp, coqc = kernel
    check_forced.check(tmp, coqc)
    assert capsys.readouterr().out.strip() == check_forced.KEY % len(check_forced.RESULTS)


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(kernel, name):
    tmp, coqc = kernel
    old, new = CHANGES[name]
    text = check_forced.source()
    assert text.count(old) == 1, name
    code, report = check_forced.compile_forced(tmp, coqc, text.replace(old, new))
    assert code != 0, (name, report[-400:])


def test_the_ticket_count_on_every_small_machine():
    """Independent of Coq: tickets cover a press exactly when there are
    at least as many as the largest number of states sent to one."""
    from itertools import product as every

    for n in (1, 2, 3):
        for move in every(range(n), repeat=n):
            fan = max(move.count(y) for y in range(n))
            for k in range(1, n + 1):
                covered = any(
                    len({(move[s], g[s]) for s in range(n)}) == n
                    for g in every(range(k), repeat=n)
                )
                assert covered == (fan <= k)


def test_on_every_small_machine_stopping_merges():
    """Independent of Coq: every machine on up to 4 states with one move and
    every stay-put test for stopped.  If a run goes from not stopped to
    stopped, the move sends two states to one."""
    from itertools import product as every

    found = 0
    for n in (2, 3, 4):
        for move in every(range(n), repeat=n):
            for stopped in every((False, True), repeat=n):
                if any(stopped[s] and not stopped[move[s]] for s in range(n)):
                    continue
                if any(not stopped[s] and stopped[move[s]] for s in range(n)):
                    found += 1
                    assert len(set(move)) < n
    assert found > 100


def test_on_every_small_machine_the_reading_rises_exactly_when_a_question_does():
    """Independent of Coq: readings in 0..n-1 on machines of up to 3 states."""
    from itertools import product as every

    for n, k in ((2, 1), (2, 2), (3, 1), (3, 2)):
        for table in every(range(n), repeat=n * k):
            step = [table[s * k:(s + 1) * k] for s in range(n)]
            for reading in every(range(n), repeat=n):
                rises = any(reading[s] < reading[t] for s, row in enumerate(step) for t in row)
                asked = any(
                    (reading[s] >= a) < (reading[t] >= a)
                    for a in range(n) for s, row in enumerate(step) for t in row
                )
                assert rises == asked

