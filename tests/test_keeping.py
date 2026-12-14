from itertools import product
from types import SimpleNamespace

import pytest

from research.frame import check_keeping as kept
from scripts import check_closure as gate


def test_keeping_separates_examples_and_assumptions():
    assert set(kept.CLAIMS) == set(gate.KEEPING_SCOPES)
    assert not (kept.CLAIMS.keys() & kept.first.CLAIMS.keys())
    assert {"L-P19", "L-P27", kept.KEPT + "lost"}.isdisjoint(kept.CLAIMS)
    assert kept.SPARE in kept.CLAIMS[kept.KEPT + "room"]
    assert {"Spread.two", "Chairs.no_entry"} <= kept.CLAIMS["L-P19b"]
    assert {"Keeping.yes_forever", "Keeping.string_distinct_times"} <= kept.CLAIMS[kept.REMARK]
    for key in {**kept.first.CLAIMS, **kept.CLAIMS}:
        r = gate.REVIEWS[key]
        assert r.replay == gate.BatchReplay("research/frame/check_keeping.py", key)
        assert set(kept.SOURCES.values()) <= r.files.keys()


def test_unexpected_assumption_is_fatal(tmp_path, monkeypatch):
    with pytest.raises(ValueError):
        kept.check_lean("Spare", "'Spare.exact' depends on axioms: [sorryAx]")
    monkeypatch.setattr(kept.subprocess, "run", lambda *a, **kw: SimpleNamespace(stdout="Axioms:\n"))
    with pytest.raises(ValueError):
        kept.read_coq(tmp_path)


def test_mixed_closings_identify_age_only_from_open():
    for moves in product((1, 2), repeat=6):
        for start in (0, 1):
            stack = [start] + [1] * len(moves)
            for t, c in enumerate(moves, 1):
                stack = [stack[0] or c] + stack[:-1]
                if start == 0:
                    assert stack.index(0) == t
                else:
                    assert stack == [1] * 7
                assert stack[0] == (start or moves[0])


def test_spread_needs_column_limit_and_does_not_imply_recovery():
    # Each unit is divided into two half shares. Rows are the two starts.
    split = ((1, 1), (1, 1))
    crowded = ((2, 0), (2, 0))
    for table in (split, crowded):
        assert all(sum(row) == 2 for row in table)
        assert table[0] == table[1]
    assert list(map(sum, zip(*split))) == [2, 2]
    assert list(map(sum, zip(*crowded))) == [4, 0]
