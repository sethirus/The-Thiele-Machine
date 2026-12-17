"""Check the two-pair example and the comparison used in the joint test."""
from fractions import Fraction
from math import log2

import pytest


def divergence(score, comparison):
    yes = score * log2(score / comparison)
    if score == 1:
        return yes
    return yes + (1 - score) * log2((1-score) / (1-comparison))


def test_two_pairs_at_two_fifths():
    # n=10, k=2, p=1/10, initial entropy zero. a=16/25.
    # L=D(2/5 || 1/4) in bits. Use only integer comparisons at the cutoff.
    f = Fraction(2, 5)
    r = Fraction(1, 4)
    odds = (f / r)**2 * ((1-f)/(1-r))**3
    assert odds == Fraction(4096, 3125)
    # The older lower bound 2F - h(F) is negative.
    assert 2**4 * f**2 * (1-f)**3 < 1

    def within_bound(ticks, reserve):
        return odds**(9*ticks + reserve) <= 2**(5 * 16 * 12)

    assert within_bound(271, 16)
    assert not within_bound(272, 16)
    assert within_bound(273, 0)
    assert not within_bound(274, 0)


@pytest.mark.parametrize("pairs", [1, 2, 5, 10])
def test_comparison_endpoint(pairs):
    r = 2.0**-pairs
    for f in (r, r + 0.01, 0.9, 1.0):
        cost = divergence(f, r)
        assert cost >= 0
        assert (cost == 0) == (f == r)
        for i in range(1, 50):
            assert divergence(f, r * i/50) > cost
        if f == 1:
            assert cost == pairs
    # Below the threshold the best comparison has v=F, not v=r.
    assert divergence(r/2, r/2) == 0 < divergence(r/2, r)


def test_joint_is_not_the_product_of_the_two_pass_rates():
    # Each entry gives the combined probabilities of Bell outcomes on
    # two pairs. The two pass marginals agree between experiments.
    correlated = {(0, 0): 1, (1, 1): 1}
    opposed = {(0, 1): 1, (1, 0): 1}
    for outcomes in (correlated, opposed):
        assert all(sum(w*bits[i] for bits, w in outcomes.items()) == 1 for i in (0, 1))
    assert correlated[1, 1] == 1 and opposed.get((1, 1), 0) == 0


def test_proof_report_checks_every_result():
    from research.frame.check_joint_floor import check_report
    good = "".join(f"'JointFloor.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   for name in ("least", "positive", "reserve", "paper"))
    check_report("JointFloor", good)
    for bad in (good.splitlines()[0], good.replace("least", "positive"),
                good.replace("propext", "sorryAx"), good + "warning\n"):
        with pytest.raises(ValueError):
            check_report("JointFloor", bad)
