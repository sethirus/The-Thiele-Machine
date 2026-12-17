import copy
import json
import shutil
from fractions import Fraction as Q

import pytest

from research.frame import check_thesis_consequences as check

COQ_TEXT = check.COQ_FILE.read_text(encoding="utf-8")
LEAN_TEXT = check.LEAN_FILE.read_text(encoding="utf-8")
CLOSED = "Closed under the global context\n"


def coq_block(axioms):
    return "Axioms:\n" + "".join(f"{name} : statement\n" for name in sorted(axioms)) if axioms else CLOSED


COQ_REPORT = "".join(coq_block(axioms) for axioms in check.COQ.values())
LEAN_REPORT = "".join(f"'ThesisConsequences.{name}' depends on axioms: [{check.LEAN_AXIOMS}]\n"
                      for name in check.LEAN_NAMES)


def swap(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def test_every_clause_has_a_theorem_or_a_reason():
    record = json.loads(check.RECORD.read_text(encoding="utf-8"))
    ids = [claim["id"] for claim in record["claims"] if claim.get("key") == check.KEY]
    assert ids == [f"r{n}" for n in range(14)]
    assert check.clauses() == ids
    for clause in ids:
        entry = check.CLAUSES[clause]
        assert entry.get("theorems") or entry["reason"]
    # The two sentences that only frame the others carry a reason and no theorem.
    assert [c for c in ids if "theorems" not in check.CLAUSES[c]] == ["r0", "r1", "r5"]
    # The cited collapse sentence is left to the source review.
    assert "source review" in check.CLAUSES["r0"]["reason"]
    assert "source review" in check.CLAUSES["r10"]["reason"]


def test_named_theorems_are_in_the_files():
    check.cited(COQ_TEXT, LEAN_TEXT)
    check.scan(COQ_TEXT, ".v")
    check.scan(LEAN_TEXT, ".lean")
    check.verify_coq(COQ_REPORT)
    check.verify_lean(LEAN_REPORT)
    for name in check.LEAN_NAMES:
        assert f"#print axioms ThesisConsequences.{name}\n" in LEAN_TEXT
    # The positivity and trace hypotheses of the quantum sentence are spelled out.
    for field in ("positive :", "trace_kept :", "hermitian :", "yes_stays :"):
        assert field in COQ_TEXT


@pytest.mark.parametrize("change", ["dropped", "empty", "unknown", "orphan", "extra", "field"])
def test_changed_clause_lists_fail(change):
    mapping = copy.deepcopy(check.CLAUSES)
    if change == "dropped":
        del mapping["r7"]
    elif change == "empty":
        mapping["r5"] = {"reason": "  "}
    elif change == "unknown":
        mapping["r11"]["theorems"].append("convergence_is_enough")
    elif change == "orphan":
        mapping["r8"] = {"reason": "restates the theorem"}
    elif change == "extra":
        mapping["r14"] = {"reason": "a clause the record lacks"}
    else:
        mapping["r2"]["status"] = "done"
    with pytest.raises(ValueError):
        check.clauses(mapping)


@pytest.mark.parametrize("change", ["removed", "renamed", "uncited", "lean_removed", "lean_uncited"])
def test_changed_files_fail_the_name_check(change):
    coq, lean = COQ_TEXT, LEAN_TEXT
    if change == "removed":
        coq = coq[:coq.index("Theorem bath_room_costs_heat")]
    elif change == "renamed":
        coq = swap(coq, "Theorem fixed_carrier_infinite_outside", "Theorem fixed_carrier")
    elif change == "uncited":
        coq = coq.replace("closed_finite", "assumed_finite")
    elif change == "lean_removed":
        lean = swap(lean, "theorem fixing_passes", "theorem fixing_fails")
    else:
        lean = lean.replace("Cooling.limit", "Cooling.finite")
    with pytest.raises(ValueError):
        check.cited(coq, lean)


@pytest.mark.parametrize("kind,line", [
    (".v", "Axiom shortcut : forall P:Prop, P."),
    (".v", "Proof. Admitted."),
    (".v", "Parameter room : nat."),
    (".lean", "theorem easy : 1 = 2 := by sorry"),
    (".lean", "axiom shortcut : False"),
])
def test_open_goals_and_new_assumptions_fail_the_scan(kind, line):
    text = COQ_TEXT if kind == ".v" else LEAN_TEXT
    with pytest.raises(ValueError):
        check.scan(text + "\n" + line + "\n", kind)
    # The same words inside a comment are prose and pass.
    comment = f"(* {line} *)" if kind == ".v" else f"-- {line}"
    check.scan(text + "\n" + comment + "\n", kind)


@pytest.mark.parametrize("change", ["axiom", "fewer", "missing", "prelude"])
def test_changed_coq_reports_fail(change):
    blocks = [coq_block(axioms) for axioms in check.COQ.values()]
    if change == "axiom":
        blocks[0] = coq_block({"ThesisConsequences.shortcut"})
    elif change == "fewer":
        blocks[1] = CLOSED
    elif change == "missing":
        blocks.pop()
    else:
        blocks.insert(0, "Warning: something else\n")
    with pytest.raises(ValueError):
        check.verify_coq("".join(blocks))


@pytest.mark.parametrize("change", ["sorry", "axiom", "missing", "warning"])
def test_changed_lean_reports_fail(change):
    rows = LEAN_REPORT.splitlines()
    if change == "sorry":
        rows[6] = rows[6].replace("[propext", "[sorryAx, propext")
    elif change == "axiom":
        rows[0] = rows[0].replace("Quot.sound]", "Quot.sound, ThesisConsequences.shortcut]")
    elif change == "missing":
        rows.pop(3)
    else:
        rows.insert(0, "ThesisConsequences.lean:1:0: warning: declaration uses 'sorry'")
    with pytest.raises(ValueError):
        check.verify_lean("\n".join(rows) + "\n")


def test_finite_witnesses():
    check.witnesses()
    half = Q(1, 2)
    # A two-state step that sends everything to state 0. Its rows sum to one.
    # State 0 is a closed set entered from state 1, the columns sum to 2 and 0,
    # and one step from the even spread puts all the chance on state 0.
    merge = ((Q(1), Q(0)), (Q(1), Q(0)))
    assert all(sum(row) == 1 for row in merge)
    assert merge[0][1] == 0 and merge[1][0] > 0
    columns, lumpy = check.collision(merge)
    assert columns == [2, 0] and lumpy == 1 > half
    # The swap keeps the even spread and enters no closed set: neither state
    # alone is closed, and the pair has no outside.
    swap_step = ((Q(0), Q(1)), (Q(1), Q(0)))
    assert check.collision(swap_step) == ([1, 1], half)
    # A step that keeps the even spread and is not one-to-one.
    blend = ((half, half), (half, half))
    assert check.collision(blend) == ([1, 1], half)
    # Replacing any spread by the thermal spread of two equal energies fixes
    # the even spread. With unequal weights 1 and 3 the same replacement moves it.
    def settle(spread, weights):
        total = sum(weights)
        return tuple(sum(spread) * w / total for w in weights)

    even = (half, half)
    assert settle(even, (Q(5), Q(5))) == even
    assert settle(even, (Q(1), Q(3))) == (Q(1, 4), Q(3, 4)) != even
    assert settle((Q(1, 5), Q(4, 5)), (Q(5), Q(5))) == even


@pytest.mark.coq
def test_coq_replay_and_changes(tmp_path):
    room = check.coq_imports(tmp_path / "coq")
    check.verify_coq(check.coq_report(room, COQ_TEXT))
    proof = "  intros [lm hm] [lo ho]. exists (list_prod lm lo). intros [m o]. apply in_prod; auto.\n"
    changes = {
        # A theorem proved from a new axiom compiles and changes the report.
        "axiom": swap(swap(COQ_TEXT, proof, "  apply shortcut.\n"),
                      "(** Two finite factors give a finite product. *)\n",
                      "Axiom shortcut : forall P:Prop, P.\n"),
        # A proof left open is reported as an assumption of its own theorem.
        "open": swap(COQ_TEXT, proof + "Qed.", "Admitted."),
        # With the thesis's hypothesis taken away, the proof has no column bound
        # to pass to closed_finite. The merging step in test_finite_witnesses
        # shows the statement itself is then false.
        "hypothesis": swap(COQ_TEXT, "  step P -> keeps_even P -> closed P Y -> enters P Y ->\n"
                                     "  ~exists l, forall x, Y x <-> In x l.\n"
                                     "Proof.\n  intros [nn rows] cols cl",
                           "  step P -> closed P Y -> enters P Y ->\n"
                           "  ~exists l, forall x, Y x <-> In x l.\n"
                           "Proof.\n  intros [nn rows] cl"),
        # A removed theorem leaves the report without its entry.
        "removed": COQ_TEXT[:COQ_TEXT.index("(** The sentence on the heat bath")],
    }
    for name, text in changes.items():
        with pytest.raises(ValueError):
            check.verify_coq(check.coq_report(room, text))
        if name in ("axiom", "open"):
            with pytest.raises(ValueError):
                check.scan(text, ".v")
    # The unchanged file still passes in the same folder.
    check.verify_coq(check.coq_report(room, COQ_TEXT))


@pytest.mark.per_test_timeout(600)
def test_lean_replay_and_changes(tmp_path):
    if shutil.which("lake", path=check.tools()["PATH"]) is None:
        pytest.skip("the Lean replay requires lake")
    room = check.lean_imports(tmp_path / "lean")
    check.verify_lean(check.lean_report(room, LEAN_TEXT))
    passes = "  by_contra different\n  exact Cooling.limit u v f h different fixed\n"
    changes = {
        # An open goal is reported as a warning and as the axiom sorryAx.
        "open": swap(LEAN_TEXT, passes, "  sorry\n"),
        # A new axiom used in a proof is listed against the theorem.
        "axiom": swap(swap(LEAN_TEXT, passes, "  exact (shortcut _ : v = u)\n"),
                      "/-- A step that fixes the even mixture passes",
                      "axiom shortcut : ∀ P : Prop, P\n\n"
                      "/-- A step that fixes the even mixture passes"),
        # With the hypothesis of a different limit taken away, the proof has
        # nothing to pass to Cooling.limit.
        "hypothesis": swap(LEAN_TEXT, "    (different : v ≠ (d : ℝ)⁻¹ • (1 : E)) : F 1 ≠ 1 :=",
                           "    : F 1 ≠ 1 :="),
        # A removed theorem leaves the report without its line.
        "removed": swap(LEAN_TEXT, "#print axioms ThesisConsequences.two_level_rates\n", ""),
    }
    for name, text in changes.items():
        with pytest.raises(ValueError):
            check.verify_lean(check.lean_report(room, text))
        if name in ("open", "axiom"):
            with pytest.raises(ValueError):
                check.scan(text, ".lean")
    check.verify_lean(check.lean_report(room, LEAN_TEXT))
