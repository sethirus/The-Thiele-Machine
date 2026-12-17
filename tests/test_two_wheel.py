"""Check the Lean arrival lists against the independent outgoing-arc generator."""
import pytest

from research.frame.check_two_wheel import verify
from research.frame.growth.reserve import family
from research.frame.growth.stationary import budgets, cutoff


@pytest.mark.parametrize("p", [*range(19), 31, 32])
def test_lists(p):
    d = cutoff(p)
    n = p + 4
    for a, button in enumerate(d.buttons):
        arrivals = {0: {p+2}, 1: {0, p+3}, p+2: {p, p+1, p+3}}.get(a, {a-2, a-1})
        assert button == tuple(n if i == a else a if i in arrivals else i
                               for i in range(n+1))
    assert budgets(d) == (2, (20*2**p - 2*(-1)**p)//3)
    assert budgets(family(p+2))[1] - budgets(d)[1] == (-1)**p


def test_two_layouts():
    a, b = family(20), cutoff(18)
    assert a.starts == b.starts == frozenset(range(23))
    assert a.tickets == b.tickets == (2,)*22
    assert a.buttons != b.buttons
    assert budgets(a)[1] == 1747627
    assert budgets(b) == (2, 1747626)


@pytest.mark.parametrize("p", range(5))
def test_fixed_wiring(p):
    d = cutoff(p)
    width = budgets(d)[1]
    last = d.lifetime(width-1)
    assert last is not None
    # Reach the fixed point, then provide one more step from all live pairs.
    row = d.initial
    for t in range(d.n * width + 1):
        new = d.step(row)
        if row == new:
            break
        row = new
    else:
        pytest.fail("no fixed point")
    assert last < t
    size, wires = d.wire(t+1)
    assert size == width
    for f, w in zip(d.buttons, wires, strict=True):
        assert len(set(w.values())) == len(w) == size * d.n
        for (x, i), (y, j, ticket) in w.items():
            assert 0 <= ticket < 2
            if i < row[x]:
                assert y == f[x] and 0 <= j < row[y]


def test_incomplete_or_unsafe_report():
    lines = ["'TwoWheel.reading' depends on axioms: [propext, Quot.sound]"]
    lines.extend(f"'TwoWheel.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                 for name in ("graph", "construct", "whole", "fractional", "size", "difference", "example23"))
    report = "\n".join(lines)
    verify("TwoWheel", report)
    for bad in ("\n".join(lines[:-1]), report.replace("Classical.choice", "sorryAx"),
                report.replace("reading", "another"), report + "\nwarning"):
        with pytest.raises(RuntimeError):
            verify("TwoWheel", bad)
