"""The machine's definition and the root theorem in Lean: the comparison
with the kernel, the replay, and weakened sources that must fail."""
import shutil

import pytest

from research.frame import check_machine

SOURCE = (check_machine.HERE / "Machine.lean").read_text()
pytestmark = [
    pytest.mark.per_test_timeout(1800),
    pytest.mark.skipif(shutil.which("lake") is None, reason="needs the Lean toolchain"),
]


def test_every_clause_has_its_kernel_clause():
    check_machine.clauses(check_machine.HERE.parents[1])
    assert len(check_machine.CLAUSES) == 10


def test_a_missing_kernel_clause_is_noticed(tmp_path):
    for name in check_machine.KERNEL:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        text = (check_machine.HERE.parents[1] / name).read_text()
        target.write_text(text.replace("ax_cost A P X i >= 1", "ax_cost A P X i >= 0"))
    with pytest.raises(RuntimeError, match="the kernel lacks"):
        check_machine.clauses(tmp_path)


def test_replay(tmp_path):
    code, out = check_machine.compile_module(tmp_path, "Machine")
    assert code == 0
    assert out.splitlines() == [check_machine.line(name, axioms)
                                for name, axioms in check_machine.REPORTS["Machine"].items()]


MUTATIONS = {
    "a toll of nothing": ("def Toll : Prop := ∀ s i, X.Exits s i → 1 ≤ X.cost i",
                          "def Toll : Prop := ∀ s i, X.Exits s i → 0 ≤ X.cost i"),
    "no growth": ("def Grows : Prop := ∀ s i, X.read s ≤ X.read (X.step s i)",
                  "def Grows : Prop := ∀ (s : X.State) (i : X.Instr), True"),
    "a merge without a rise": ("    (ex : X.Exits s i) : ¬ X.KeepsApart room i := by",
                               "    (ex : True) : ¬ X.KeepsApart room i := by"),
    "an endless room": (
        "theorem raise_merges (g : X.Grows) {room : Set X.State} (fin : room.Finite)",
        "theorem raise_merges (g : X.Grows) {room : Set X.State} (fin : True)"),
    "a room that leaks": (
        "    {s : X.State} {i : X.Instr} (cl : X.ClosedUnder room i) (hs : s ∈ room)",
        "    {s : X.State} {i : X.Instr} (cl : True) (hs : s ∈ room)"),
    "one place more": ("      (∀ n ≤ T, X.turns tr n x ∈ room) → T + 1 ≤ room.card := by",
                       "      (∀ n ≤ T, X.turns tr n x ∈ room) → T + 2 ≤ room.card := by"),
    "merges in the count": (
        "    (inj : ∀ i, X.StepInjective i) :\n    ∃ x tr, starts x ∧ ∀ (room : Finset X.State) (T : ℕ),",
        "    (inj : True) :\n    ∃ x tr, starts x ∧ ∀ (room : Finset X.State) (T : ℕ),"),
    "a free latch": ("theorem freeLatch_not_member (starts : Bool → Prop) : ¬ freeLatch.Member starts := by",
                     "theorem freeLatch_not_member (starts : Bool → Prop) : freeLatch.Member starts := by"),
    "a return after a rise": (
        "    (up : ¬ X.read (X.run tr x) ≤ X.read x) : X.run back (X.run tr x) ≠ x := by",
        "    (up : True) : X.run back (X.run tr x) ≠ x := by"),
}


@pytest.mark.parametrize("name", sorted(MUTATIONS))
def test_weakened_source_fails(tmp_path, name):
    old, new = MUTATIONS[name]
    assert SOURCE.count(old) == 1
    code, out = check_machine.compile_module(tmp_path, "Machine", SOURCE.replace(old, new))
    assert code != 0 and "error" in out


def test_source_declares_nothing():
    for word in ("sorry", "axiom ", "admit", "native_decide"):
        assert word not in SOURCE
