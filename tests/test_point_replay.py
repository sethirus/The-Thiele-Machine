from subprocess import CompletedProcess

import pytest

from research.frame import check_point as point
from scripts import check_closure as gate


def test_each_point_claim_has_a_proof():
    assert set(point.CLAIMS) == set(gate.POINT_SCOPES)
    assert len(point.CLAIMS) == 25
    assert all(point.CLAIMS.values())
    assert "PointCheck.same_move" in point.SPEC["merge"]
    assert "lost" not in point.SPEC


def test_shared_replay_is_local_and_rejects_missing_claims(monkeypatch):
    calls = []
    def run(*args, **kwargs):
        calls.append(args)
        return CompletedProcess(args, 0, stdout="L-P1\nL-P2\n")
    monkeypatch.setattr(gate.subprocess, "run", run)
    first = gate.REVIEWS["L-P1"].replay
    cache = {}
    assert first(gate.ROOT, cache) == "L-P1"
    assert gate.REVIEWS["L-P2"].replay(gate.ROOT, cache) == "L-P2"
    with pytest.raises(ValueError, match="L-P3"):
        gate.REVIEWS["L-P3"].replay(gate.ROOT, cache)
    assert len(calls) == 1
    first(gate.ROOT)
    assert len(calls) == 2


@pytest.mark.parametrize("bad", ["", "Axioms:\nfalse_fact : False\n"])
def test_missing_or_open_proof_rejected(bad, tmp_path, monkeypatch):
    n = len(set.union(*point.CLAIMS.values()))
    report = "Closed under the global context\n" * (n - 1) + bad
    monkeypatch.setattr(point.subprocess, "run",
                        lambda *a, **kw: CompletedProcess(a, 0, stdout=report))
    with pytest.raises(ValueError, match="assumption"):
        point.closed_reports(tmp_path)


def test_examples_cannot_hide_a_failure():
    for module in point.MODULES[:4]:
        with pytest.raises(ValueError):
            point.check_examples(module, "failures: 1\nfailures: 0\ntotal failures: 1\n")
