"""Reject stale crosswalks, unwired print results and missing paper dependencies."""
import pytest

from scripts import check_closure as gate, paper_scope as scope


@pytest.fixture(scope="module")
def records():
    return (gate.ROOT / scope.GUIDE).read_text(), gate.inventory(gate.ROOT)


def test_all_passages_are_accounted_for(records):
    text, inventory = records
    missing = scope.check(text, inventory, gate.REVIEWS)
    assert len(scope.SEALED_ROWS) == 7 and len(scope.PRICE_ROWS) == 14
    assert missing == scope.dependencies() - gate.REVIEWS.keys()
    if "PAPERS" in gate.REVIEWS:
        assert not missing
        assert scope.dependencies().issubset(gate.REVIEWS["PAPERS"].requires)


def test_missing_or_changed_row(records):
    text, inventory = records
    for label in (*scope.SEALED_ROWS, *scope.PRICE_ROWS):
        with pytest.raises(ValueError, match="Changed passage"):
            scope.check(text.replace("| "+label+" |", "| Unknown |"), inventory, gate.REVIEWS)


def test_new_theorem_or_disconnected_evidence(records):
    text, inventory = records
    for source in (scope.ROOM, scope.SEALED):
        added = {"X:new": gate.Obligation("Proof", source, "New")}
        with pytest.raises(ValueError, match="Unmapped result"):
            scope.check(text, {**inventory, **added}, gate.REVIEWS)
        detached = {k: r for k, r in gate.REVIEWS.items() if source not in r.files}
        with pytest.raises(ValueError, match="No check bound"):
            scope.check(text, inventory, detached)


def test_long_proof_requirements_are_preserved(records):
    text, inventory = records
    for k in ("TREE-TWELVE", "L-T30b", "MEMORY", "T35-ROOM", "JOINT-TEST"):
        reviews = {key: value for key, value in gate.REVIEWS.items() if key != k}
        assert k in scope.check(text, inventory, reviews)
    # The clock table has two entries at height six. The owner withdrew the
    # kernel check of their lower bounds; its row stays, and the room review
    # is still required.
    assert "height 6 in 9–12 slots" in inventory["T35-DIST"].scope
    assert "T35-DIST" in text
    assert "T35-DIST" in gate.withdrawn(gate.ROOT, inventory)
    for key in ("L-T35", scope.SPEC+"tree-floors"):
        assert "T35-ROOM" in gate.REVIEWS[key].requires
        assert "T35-DIST" not in gate.REVIEWS[key].requires


def test_printed_checks_and_tables_cover_both_papers(records, monkeypatch):
    _, inventory = records
    assert len(scope.TABLES[scope.SEALED]) == 1
    assert len(scope.TABLES[scope.ROOM]) == 10
    assert "reviewed rows entries plan" in scope.instance(inventory, gate.REVIEWS)
    monkeypatch.setitem(scope.TABLES, scope.ROOM, scope.TABLES[scope.ROOM][1:])
    with pytest.raises(ValueError, match="Unmapped display"):
        scope.instance(inventory, gate.REVIEWS)


def test_named_results_cannot_disappear_from_plan(records):
    _, inventory = records
    phantom = gate.Obligation("Proof", scope.ROOM, "New prose result")
    with pytest.raises(ValueError, match="Missing paper review"):
        scope.instance({**inventory, "ADDITIONAL": phantom}, gate.REVIEWS)
