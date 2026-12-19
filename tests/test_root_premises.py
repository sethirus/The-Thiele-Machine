"""Each premise of the root is needed: replay, a direct count, and changed
sources that must not compile."""

from pathlib import Path
from tempfile import TemporaryDirectory

import pytest

from research.frame import check_root_premises as check

pytestmark = pytest.mark.per_test_timeout(3600)


def test_the_three_machines_by_hand():
    flip = lambda b: not b
    assert flip(flip(False)) is False and flip(False) is True
    tick = lambda n: n + 1
    assert len({tick(n) for n in range(100)}) == 100
    latch = lambda b: True
    for start in (False, True):
        seen, s = {start}, start
        for _ in range(10):
            s = latch(s)
            seen.add(s)
        assert seen <= {False, True}
    assert latch(False) == latch(True)


def test_the_source_states_what_the_check_pins():
    check.stated(check.source())
    with pytest.raises(RuntimeError):
        check.stated(check.source() + "\nAxiom free : False.\n")


CHANGES = {
    "the switch grows": ("  ~ ax_grows (X:=switch) /\\", "  ax_grows (X:=switch) /\\"),
    "the counter merges": (
        "  ax_thiele counter (fun n => n = 0) /\\ forall i, ax_step_injective counter i.",
        "  ax_thiele counter (fun n => n = 0) /\\ ~ ax_step_injective counter tt."),
    "the latch keeps apart": (
        "  ~ ax_step_injective latch tt /\\", "  ax_step_injective latch tt /\\"),
    "the latch needs more room": (
        "    (forall n, n <= T -> In (turns latch w n x) row) /\\ ~ (T + 1 <= length row).",
        "    (forall n, n <= T -> In (turns latch w n x) row) /\\ T + 1 <= length row."),
}


@pytest.fixture(scope="module")
def room():
    with TemporaryDirectory(prefix="root-premises-") as directory:
        tmp = Path(directory)
        coqc = check.check(tmp)
        yield tmp, coqc


def test_the_replay_passes(room):
    assert (room[0] / "RootPremises.vo").exists()


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(room, name):
    tmp, coqc = room
    old, new = CHANGES[name]
    text = check.source()
    assert text.count(old) == 1
    code, _ = check.compile_text(tmp, coqc, text.replace(old, new))
    assert code != 0
