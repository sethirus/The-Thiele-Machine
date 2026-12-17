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


def test_five_wires_finite_ceiling():
    from research.frame import check_read as replay

    # Sixteen consecutive deliveries. Include the starting cost and
    # use a rational *upper* bound on both tolerance logarithms.
    a, p = Fraction(81, 100), Fraction(1, 18)
    assert 0 < p < 1 - a
    weights = [a**i / (1-p-a**i) for i in range(1, 17)]
    assert 2**19 < 100**3 < 2**20
    log100 = Fraction(20, 3)
    theta = 2*a/(1+a)
    past = 5*theta/(1-theta)
    assert past == Fraction(810, 19)
    bill = 5*sum(weights) + weights[-1]*(past + 2*(log100+1))
    assert Fraction(65998, 1000) < bill < 66
    assert 90 < log100 + 1/p + bill < 91
    assert 16*2**91 == 2**95
    assert "W ≤ 2^95" in (HERE / "weak_rate.md").read_text()
    printed = (HERE.parents[1] / "monograph/collective_rate.tex").read_text()
    for phrase in (r"$2^{245}$", r"$J=2^{91}$", r"$p=1/18$", r"$W\le 2^{95}$"):
        assert phrase in printed
    from scripts import check_closure as gate
    proof = gate.REVIEWS["ECHO-FIVE"]
    assert {"L-91q", "SYNTHESIS"} <= set(proof.requires)
    assert {"monograph/collective_rate.tex", "research/frame/FiveWires.lean"} <= proof.files.keys()
    report = "\n".join(f"'FiveWires.{lemma}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for lemma in ("tolerance", "limit", "histories", "device"))
    replay.verify("FiveWires", report)
    with pytest.raises(ValueError):
        replay.verify("FiveWires", report.replace("Quot.sound", "sorryAx"))
    with pytest.raises(ValueError):
        replay.verify("FiveWires", "\n".join(report.splitlines()[:-1]))


def test_sixty_four_device_and_suffix_are_checked_separately():
    from research.frame import check_read as replay
    from scripts import check_closure as gate

    name = "ReadSixtyFour"
    order = (*replay.MODULES, *replay.LIMITS)
    for dep in ("CollectiveOptimum", "ReadBiased"):
        assert order.index(dep) < order.index(name)
    assert f"research/frame/{name}.lean" in gate.REVIEWS["L-91q"].files
    lines = [f"'{name}.{lemma}' depends on axioms: [propext, Classical.choice, Quot.sound]"
             for lemma in ("transfer", "device", "biased")]
    replay.verify(name, "\n".join(lines))
    for lost in lines:
        with pytest.raises(ValueError):
            replay.verify(name, "\n".join(line for line in lines if line != lost))


def test_supplement_s16_and_s7c_five_wire_bound():
    # Recompute the earlier sufficient horizon, independently of its
    # rounding to about 2^245 on supplement page S9.
    q, b = Fraction(9, 10), 5
    a = q*q
    assert b*a >= 2*(1-a)
    x, y = Fraction(72547, 10000), Fraction(72548, 10000)
    assert x*x < 2*b/(1-a) < y*y

    def gamma(root):
        return a*(b/(1-a) + 2 + 2*q*root)

    lo, hi = Fraction(57890, 10000), Fraction(57891, 10000)
    assert lo**2 < gamma(x) < gamma(y) < hi**2
    assert Fraction(24258, 100) < (1+lo)**2/(1-a)
    assert (1+hi)**2/(1-a) < Fraction(24260, 100)
    # S7(c) gives exp(-delta L). Since 8/3 < e < 3,
    # 4 < ln(100) < 5. Include rounding up to a whole step.
    assert 3**4 < 100 < Fraction(8, 3)**5
    assert 2**244 == 4*2**242 < 5*2**243 + 1 < 2**246
