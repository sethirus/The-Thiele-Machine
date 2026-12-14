"""Exact arithmetic for the finite comparison, independent of the asymptotic cutoff."""
from fractions import Fraction as Q
from pathlib import Path


def test_earlier_necessary_condition():
    # 3 log2(3) < 5 gives L < 1/4. Check both coefficients in n.
    assert 3**3 < 2**5
    loss = Q(3, 4) * Q(5, 3) - 1
    remaining = (1 - 2 * Q(1, 4))**2
    assert (1 - remaining) * loss < remaining
    assert remaining * loss < remaining


def test_finite_clocks():
    p = delta = Q(1, 4)
    s = (1 + (1 - 2*p)) / 2
    g = 1 - (1 - 2*p)**2 / s**2
    assert 1 - s == Q(1, 4)
    # ln(4) < 2, also seen by summing exp(2) through degree two.
    assert 1 + 2 + 2**2 // 2 > 4
    unit = (4*s**2 + s + 2) / g
    budget = 8*(4/delta)*unit/delta
    assert delta * 2**2 == 1
    shift = 2 + budget + 4/delta
    rate = budget / (1 - (1 - 2*p)**2)
    assert (unit, shift, rate) == (9, 4626, 6144)
    text = (Path(__file__).parents[1] / "research/frame/comparison.md").read_text()
    assert "4627 + r + 6144k" in text and "2 + r + 18k" in text
    for r, cutoff in enumerate((10771, 16916, 29205, 53782)):
        k = 2**r
        assert cutoff == 1 + r + shift + k*rate
        for exponent in (cutoff-1, cutoff):
            n = 2**exponent
            t = n // k
            assert t*k == n
            # Compute the actual signed slack at T = n/k.
            slack = rate*(n+1) - t*(exponent-r-shift)
            assert slack == (rate if exponent < cutoff else rate-t)
            assert (slack < 0) == (exponent == cutoff)
        alarm = 2 + r + 2*int(unit)*k
        for exponent in (alarm-1, alarm):
            n = 2**exponent
            t = n // k
            assert (t*(exponent-r-1) > 2*unit*n) == (exponent == alarm)


def test_single_wire_supply_cutoff():
    # Keep all n wires under noise, and count each reset as one supply.
    for q in (0, 1, 2, 10):
        cutoff = 10771 + 6144*q
        for exponent in (cutoff - 1, cutoff):
            n = 2**exponent
            r = q*n
            assert 3*n*Q(1, 4) < n + 1 + r
            slack = 6144*(n+1+r) - n*(exponent-4626)
            assert slack == (6144 if exponent < cutoff else 6144-n)
            assert (slack < 0) == (exponent == cutoff)
