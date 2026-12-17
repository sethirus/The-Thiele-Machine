"""Independent series and definition checks for the weak-noise comparison."""
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

import pytest

from research.frame import check_weak_rate as check
from research.frame.collective_rate import enclosure


HERE = Path(__file__).resolve().parents[1] / "research/frame"


def test_same_series_as_the_device_theorem():
    for file in ("AgeSeries.lean", "WeakRate.lean"):
        source = "".join((HERE / file).read_text().split())
        assert "defterm(a:ℝ)(n:ℕ):=a^(n+1)/(1-a^(n+1))" in source
    trials = (HERE / "CollectiveTrial.lean").read_text().split("theorem rates ")[1]
    assert trials.count("∑' j, AgeSeries.term (q^2) j") == 2
    assert "optimum (fun _ _ => True)" in trials
    assert "optimum (fun k m => m = oddWidth k)" in trials


def test_independent_divisor_count():
    # Sum a^(j*r) by product rather than by j. Each product n has d(n)
    # ordered factor pairs. Bound omitted multiplicities by d(n) <= n.
    N = 512
    count = [0] * (N+1)
    for j in range(1, N+1):
        for m in range(j, N+1, j):
            count[m] += 1
    for a in (Fraction(1, 4), Fraction(1, 2), Fraction(81, 100)):
        value = Fraction()
        for c in reversed(count):
            value = a * value + c
        tail = a**(N+1) * (1+N*(1-a)) / (1-a)**2
        lo, hi = enclosure(a, N)
        assert lo < value + tail and value < hi
        assert max(tail, hi-lo) < Fraction(1, 10**14)
        assert value + tail < a/(1-a)**2


def test_logarithmic_bounds():
    with localcontext() as ctx:
        ctx.prec = 45
        for a in (Fraction(1, 10), Fraction(81, 100), Fraction(99, 100)):
            lo, hi = enclosure(a, 1024)
            x = 1 - Decimal(a.numerator) / a.denominator
            assert -x.ln() < x * lo.numerator / lo.denominator
            assert x * hi.numerator / hi.denominator < (1-x) * (1-x.ln())


def test_comparison_table():
    # Check the actual displayed decimal endpoints without rounding to floats.
    rows = [line.strip("|").split("|") for line in (HERE / "weak_rate.md").read_text().splitlines()
            if line.startswith("| 0.")]
    assert [row[0].strip() for row in rows] == ["0.50", "0.90", "0.99", "0.999"]
    for q, old, optimal, ratio in rows:
        a = Fraction(q) ** 2
        previous = a / (1 - a)**2
        lo, hi = enclosure(a, 1024)
        for printed, lower, upper in ((old, previous, previous), (optimal, lo, hi),
                                      (ratio, previous / hi, previous / lo)):
            left, right = map(Fraction, printed.strip().split("–"))
            assert left < lower <= upper < right


def test_replay_rejects_bad_source_and_incomplete_reports():
    with pytest.raises(ValueError, match="Different December"):
        check.check_question(b"another revision")
    good = "".join(f"'WeakRate.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   for name in ("bounds", "weak"))
    check.check_proof(good)
    for bad in (good.splitlines()[0], good.replace("weak", "bounds"),
                good.replace("propext", "sorryAx"), good + "warning\n"):
        with pytest.raises(ValueError):
            check.check_proof(bad)


def test_device_limits_in_full_replay():
    from research.frame import check_read as replay
    from scripts import check_closure as gate

    from scripts.check_closure import BatchReplay
    full = (*replay.MODULES, *replay.LIMITS)
    for dep in ("CollectiveTrial", "WeakRate"):
        assert full.index(dep) < full.index("EchoLimits")
    proof = gate.REVIEWS["RATE-LIMIT"]
    assert {f"research/frame/{m}.lean" for m in full} <= proof.files.keys()
    assert isinstance(proof.replay, BatchReplay)
    with pytest.raises(ValueError, match="RATE-LIMIT"):
        proof.replay(gate.ROOT, {"research/frame/check_read.py": {"L-91s", "L-91t"}})
    report = "\n".join(f"'{module}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for module in ("EchoLimits.both", "EchoLimits.strict", "EchoLimits.unbounded"))
    replay.verify("EchoLimits", report)
    for bad in ("", *report.splitlines(), "\n".join(report.splitlines()[:-1]),
                report.replace("both", "weak"), report.replace("Quot.sound", "sorryAx")):
        with pytest.raises(ValueError):
            replay.verify("EchoLimits", bad)
