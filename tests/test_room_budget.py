"""Independent arithmetic and finite stress cases for the reserve in 92b–c."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import pytest

from test_repeated_close import cycle_table


@pytest.mark.parametrize("presses", [1, 2, 5])
def test_external_clock_and_fixed_spare(presses):
    # A supplied clock selects one permutation, then identities.
    for rule in product(range(3), repeat=3):
        first, tickets = cycle_table(rule, 1)
        assert set(first.values()) == set(first)
        k = max(rule.count(y) for y in range(3))
        assert len(tickets) == k + 1
        repeated, _ = cycle_table(rule, presses)
        for spare in (False, True):
            timed = set()
            fixed = set()
            for x, y in enumerate(rule):
                before = (("open", x), 0)
                once = state = before
                for j in range(presses):
                    once = first[once] if j == 0 else once
                    state = repeated[state]
                    assert once[0] == state[0] == ("shut", y)
                    timed.add((once[1], spare))
                    fixed.add((state[1], spare))
            assert (0, spare) not in timed | fixed
            assert len(timed) == k
            assert len(fixed) == k * presses


def test_every_signed_three_stop_road_map():
    # All three forward roads, arbitrary stops, including a refuelling road.
    # Compare complete walks to all feasible local allowances on a grid
    # wide enough to contain every net demand.
    for r, s, t, a, b, c in product(range(-1, 2), repeat=6):
        demands = (max(r, a+s, b+t, a+c+t), max(s, c+t), t)
        feasible = [(x, y, z) for x, y, z in product(range(-3, 4), repeat=3)
                    if x >= r and y >= s and z >= t
                    and x >= a+y and x >= b+z and y >= c+z]
        assert demands in feasible
        assert tuple(map(min, zip(*feasible))) == demands


@pytest.mark.parametrize("a", [Q(0), Q(1, 4), Q(9, 10), Q(1)])
def test_terminal_reserve_even_when_the_decoder_discards_everything(a):
    # Saturate the scalar bound. The decoder acts after the capacity test.
    for length, refund in product((1, 2, 10), (Q(0), Q(1, 8))):
        before, after = Q(1), a
        initial = Q(2)
        entropy = initial
        for j in range(length):
            entropy += before - after
            if j + 1 < length:
                entropy -= refund
        capacity = entropy + after
        cost = ((1-a)*length + a) * after
        assert cost == a*(capacity - initial + refund*(length-1))
        if a > 0:
            assert cost > a*(capacity - initial + refund*(length-1) - Q(1, 100))


@pytest.mark.parametrize("d,lo,hi,rate,old,new", [
    (10, Q(334, 629), Q(137, 258), 21895, 45718, 45694),
    (100, Q(694, 755), Q(3106, 3379), 37901, 26410, 26386),
])
def test_integer_certificates_for_printed_ceilings(d, lo, hi, rate, old, new):
    # d*L = log2(A/B) at score 1-1/d. Compare integer powers, then
    # use monotonicity to enclose the floors and per-tick rounding.
    A = 2**d * (d-1)**(d-1)
    B = d**d
    assert A**lo.denominator > B**lo.denominator << (d*lo.numerator)
    assert A**hi.denominator < B**hi.denominator << (d*hi.numerator)
    for reserve in (lo, hi):
        charge = reserve * Q(99, 2401)
        assert abs(10**6*charge - rate) < Q(1, 2)
        assert 1001 // charge == old
        assert (1001-reserve) // charge == new
    root = Path(__file__).resolve().parents[1]
    paper = (root / "research/papers/sealed_dephasing.tex").read_text()
    book = (root / "monograph/monograph.tex").read_text()
    assert f"0.{100-100//d} & 0.{rate:06d} & {old:,} & {new:,}" in paper
    assert f"{new:,}" in book
