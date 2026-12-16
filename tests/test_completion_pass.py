"""Keep boundary cases, full layer counts and proof prerequisites in the review."""
import pytest

from research.frame import check_completion_pass as complete
from research.frame import check_strip_layers as layers
from research.frame import check_visit_room as visit
from scripts import check_closure as gate


def test_real_preparations_and_distance_checks():
    assert set(complete.replay()) == set(gate.COMPLETION_SCOPES)


def test_missing_term_in_rounding_comparison(monkeypatch):
    real = complete.rounded

    def changed(p, d):
        out = real(p, d)
        if (p, d) == (4, 6):
            out[0, 0] += 1
        return out

    monkeypatch.setattr(complete, "rounded", changed)
    with pytest.raises(ValueError, match="sharp gap"):
        complete.butterfly()


def test_visit_needs_the_exclusion_and_the_complete_search():
    row = "height 6 slots 8 reach -1 clean -1 boards 7749387"
    visit.validate(6, 8, row)
    for bad in ("", row.replace("7749387", "7749386"), row.replace("reach -1", "reach 531")):
        with pytest.raises(ValueError):
            visit.validate(6, 8, bad)
    assert {"L-T20", "L-T22"} <= set(gate.REVIEWS["L-T21"].requires)


def test_xor_needs_both_layers():
    report = ("registers 4, squares 30, marks 0: farthest answer held whole = 15   (boards so far 1683569)\n"
              "registers 4, squares 30, marks 1: farthest answer held whole = 23   (boards so far 52288017)")
    layers.verify_xor(4, 30, report)
    for bad in (report.splitlines()[1], report.replace("1683569", "1683568"), report.replace("23", "22")):
        with pytest.raises(ValueError):
            layers.verify_xor(4, 30, bad)


def test_wall_time_alone_is_insufficient(monkeypatch):
    monkeypatch.setattr(layers, "BOARDS", {(3, 2, 12): 182})
    rows = ("3 0 182 1 2 3 5 7 9 13 -1 -1 -1 -1 -1\n"
            "3 1 182 1 2 3 5 7 9 11 13 17 -1 -1 -1\n"
            "3 2 182 1 2 3 5 7 9 11 13 15 17 21 -1")
    layers.verify_strip(rows)
    with pytest.raises(ValueError):
        layers.verify_strip(rows.replace("9 11", "9 12"))


def test_charge_needs_the_thermal_and_the_logical_proofs():
    deps = set(gate.REVIEWS[complete.SPEC + "energy"].requires)
    assert {complete.SPEC + x for x in ("wall", "pacewall", "prices", "wide")} <= deps
    assert "L-T11" in deps
    assert "L-73b" in gate.REVIEWS["L-T11"].requires


def test_branch_rejects_missing_control_wipe_and_leftover():
    from research.uncomputation.check_branch_review import numbered
    graph = [(), (), (0, 1)]
    numbered(graph, 3, 0, "A1 B2 C3 A1 B2")
    for moves in ("A1 B2 A3", "A1 B2 C3 A- B2", "A1 B2 C3 A1"):
        with pytest.raises(ValueError):
            numbered(graph, 3, 0, moves)
    assert {"COMPILER", "TREE-CARDS"} <= set(gate.REVIEWS["BRANCH"].requires)


def test_final_counts_alone_miss_interleaving():
    from research.frame.check_tree_pace import solve
    assert solve(4, 8) == 0
    assert not solve(4, 8, separate=True)
    assert solve(4, 9, separate=True)
    assert solve(8, 10) == 103
