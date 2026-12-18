"""The alarm as a machine in Lean: the replay, an independent model of its
steps and prices, and weakened sources that must fail."""
from fractions import Fraction
from itertools import combinations
import shutil

import pytest

from research.frame import check_alarm_machine as check

SOURCE = (check.HERE / "AlarmMachine.lean").read_text()
needs_lean = pytest.mark.skipif(shutil.which("lake") is None, reason="needs the Lean toolchain")
pytestmark = pytest.mark.per_test_timeout(3600)


def failure(p, width):
    """The chance that more than half of `width` independent readings are wrong."""
    total = Fraction(0)
    for wrong in range(width + 1):
        if 2 * wrong > width:
            ways = sum(1 for _ in combinations(range(width), wrong))
            total += ways * p ** wrong * (1 - p) ** (width - wrong)
    return total


def run(p, widths):
    reading, price = Fraction(0), 0
    for width in widths:
        reading += failure(p, width)
        price += width
    return reading, price


P = Fraction(1, 10)


def test_one_reading_fails_with_the_noise_itself():
    assert failure(P, 1) == P
    assert failure(P, 3) == 3 * P ** 2 * (1 - P) + P ** 3


def test_every_check_raises_the_reading_and_is_priced():
    for width in (1, 3, 5, 7, 9):
        assert failure(P, width) > 0 and width >= 1


def test_no_run_returns_after_a_check():
    for widths in ((1,), (3, 1), (5, 5, 7)):
        reading, _ = run(P, widths)
        assert reading > 0


def test_the_price_counts_the_checks():
    for widths in ((1,), (3, 1), (5, 5, 7), (1,) * 9):
        _, price = run(P, widths)
        assert len(widths) <= price


def test_a_wider_check_costs_more_and_risks_less():
    values = [failure(P, width) for width in (1, 3, 5, 7, 9)]
    assert values == sorted(values, reverse=True)


def test_cheap_checks_cannot_stay_under_a_half_for_long():
    """Width one for every check: the risk passes a half after five checks."""
    reading, price = run(P, (1,) * 6)
    assert reading > Fraction(1, 2) and price == 6


def test_the_source_states_the_law_on_the_machine():
    check.stated()


def test_a_law_off_the_machine_is_noticed(tmp_path, monkeypatch):
    changed = tmp_path / "AlarmMachine.lean"
    changed.write_text(SOURCE.replace("have r := (alarm p).root m", "have r := trivial"))
    monkeypatch.setattr(check, "HERE", tmp_path)
    with pytest.raises(RuntimeError, match="lacks"):
        check.stated()


@pytest.fixture(scope="module")
def built(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("alarm-machine")
    check.imports(tmp)
    return tmp


@needs_lean
def test_replay(built):
    code, out = check.compile_one(built, check.MODULE)
    assert code == 0
    assert out.splitlines() == [check.line(name, axioms)
                                for name, axioms in check.REPORTS.items()]


MUTATIONS = {
    "a free check": ("  cost := fun c => c.1", "  cost := fun _ => 0"),
    "a check that adds no risk": (
        "  step := fun q c => q + Alarm.falseAlarm p (card c)",
        "  step := fun q _ => q"),
    "noise of nothing": (
        "theorem member {p : Prob} (hp : 0 < (p:ℝ)) :",
        "theorem member {p : Prob} (hp : True) :"),
    "a rise without noise": (
        "theorem every_check_raises {p : Prob} (hp : 0 < (p:ℝ)) (q : ℝ) (c : Check) :",
        "theorem every_check_raises {p : Prob} (hp : True) (q : ℝ) (c : Check) :"),
    "a clock without the risk bound": (
        "    (pos : 0 < tr.length) (ok : (alarm p).read ((alarm p).run tr 0) ≤ 1/2) :",
        "    (pos : 0 < tr.length) (ok : True) :"),
    "a clock at any noise": (
        "theorem clock {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (tr : List Check)",
        "theorem clock {p : Prob} (hp : 0 < (p:ℝ)) (half : True) (tr : List Check)"),
    "half the bill": (
        "      (2 * Uniform.K p) * (log 2 * ((alarm p).total tr : ℝ)) := by\n  let a",
        "      (Uniform.K p) * (log 2 * ((alarm p).total tr : ℝ)) := by\n  let a"),
    "more checks than price": (
        "theorem checks_paid (p : Prob) (tr : List Check) : tr.length ≤ (alarm p).total tr := by",
        "theorem checks_paid (p : Prob) (tr : List Check) : tr.length + 1 ≤ (alarm p).total tr := by"),
}


@needs_lean
@pytest.mark.parametrize("name", sorted(MUTATIONS))
def test_weakened_source_fails(built, name):
    old, new = MUTATIONS[name]
    assert SOURCE.count(old) == 1
    code, out = check.compile_one(built, check.MODULE, SOURCE.replace(old, new))
    assert code != 0 and "error" in out


def test_source_declares_nothing():
    for word in check.BANNED:
        assert word not in SOURCE
