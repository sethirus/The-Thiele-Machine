"""Check the scope and the delicate endpoints of the log-mean comparison."""
import math
from types import SimpleNamespace

import pytest

from scripts import check_closure as gate


def score(v, x):
    if v == 0:
        return sum(map(math.log, x))/len(x)
    # expm1 and log1p avoid subtracting nearly equal floating point values.
    return math.log1p(sum(math.expm1(v*math.log(a)) for a in x)/len(x))/v


def test_dial_examples_and_a_moving_list():
    x = (1, 1/4)
    assert [math.exp(score(v, x)) for v in (1, 0, -1)] == pytest.approx([5/8, 1/2, 2/5])
    for v in (-1e-12, 1e-12):
        assert score(v, (1, 1/4 + v)) == pytest.approx(math.log(1/2), abs=1e-10)
        assert score(v, (1, 1)) == 0
    with pytest.raises(ValueError):
        score(0, (0, 1))


@pytest.mark.parametrize("v", [-8, -1, -0.01, 0.01, 0.5, 0.999])
def test_pair_orientation_and_ties(v):
    for x, y in ((1, 0.25), (0.25, 1), (1, 1)):
        left = 4*(1-v)*(x**(v/2)-y**(v/2))**2
        right = v**2*(x-y)*(y**(v-1)-x**(v-1))
        assert left <= right
        assert (left == right) == (x == y)


def test_omitting_either_condition_can_reverse_the_conclusion():
    # Zero weights, unequal static list. The dial alone gives m'=v'K,
    # but entropy is positive and energy zero.
    x = (1, 1/4)
    assert score(-1, x) < score(0.5, x)
    # A uniformly fading list has H=E=0 yet violates the derivative identity.
    assert score(-1, (0.5, 0.5)) < score(0.5, (1, 1))


def test_replay_rejects_missing_extra_or_unproved_reports(monkeypatch):
    row = gate.REVIEWS["L-91n"]
    assert {"monograph/crossing.tex", "research/frame/Crossing.lean",
            "tests/test_crossing.py"} <= row.files.keys()
    assert {"L-91m", "L-91n"} <= gate.RESEARCH_DEPENDENCIES["RESERVOIR-READ"]
    lines = [f"'Crossing.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
             for name in ("score_formula", "continuous_score", "through_zero", "square",
                          "ordered", "pair", "sum_pairs", "slope", "backwards")]
    checks = []
    monkeypatch.setattr(gate, "room_cases", lambda root, *cases: checks.extend(cases))
    def run(cmd, **kwargs):
        assert cmd[-1].endswith("/Crossing.lean") and kwargs["check"]
        return SimpleNamespace(stdout="\n".join(reports))
    monkeypatch.setattr(gate.subprocess, "run", run)
    for reports in (lines[:-1], lines+["warning"], lines[:-1]+["sorryAx"]):
        with pytest.raises(ValueError, match="crossing"):
            row.replay(gate.ROOT)
    assert not checks
    reports = lines
    assert row.replay(gate.ROOT) == "L-91n"
    assert "tests/test_crossing.py" in checks
