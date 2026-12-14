"""Small exact minima from all total maps, including the zero-press corner."""
from itertools import product

import pytest


def feasible(states, resting, moving, presses, *, pooled=True):
    # Rename the starts first, putting all the resting starts first.
    # Every other state may display zero without harming any condition.
    if states < resting + moving:
        return False
    zeros = (*range(resting), *range(resting + moving, states))
    for tail in product(zeros, repeat=states-resting):
        button = (*range(resting), *tail)
        frontier = set(range(resting+moving))
        before = set()
        for _ in range(presses):
            before = before | frontier if pooled else frontier
            if len({button[i] for i in before}) != len(before):
                break
            frontier = {button[i] for i in frontier}
        else:
            return True
    return False


@pytest.mark.parametrize("resting,moving,presses", [(l, m, t) for l, m, t in product(range(4), repeat=3) if l+m <= 5])
def test_bound_and_construction(resting, moving, presses):
    total = resting + moving
    expected = total + (1 if moving and not (resting or presses) else presses*moving)
    # Test both sides of the boundary wherever the candidate fits five states.
    for size in range(total, min(5, expected)+1):
        assert feasible(size, resting, moving, presses) == (size == expected)


def test_comparing_only_the_same_time_changes_the_answer():
    # One nonresting start can be sent straight to a loop on zero.
    assert feasible(2, 0, 1, 2, pooled=False)
    assert not feasible(2, 0, 1, 2)
    assert feasible(3, 0, 1, 2)


def test_seven_and_million():
    assert 1 + (2+1)*(3-1) == 7
    assert 2**19 < 1 + (10**6+1)*(2-1) <= 2**20


@pytest.mark.parametrize("change", ["missing", "duplicate", "unknown"])
def test_proof_reports(change):
    from research.frame.check_seats import check_reports

    lines = ["'Seats.itinerary' depends on axioms: [propext, Quot.sound]"]
    lines.extend(f"'Seats.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                 for name in ("build", "noPress", "empty", "bits"))
    check_reports("\n".join(lines))
    broken = {"missing": lines[:-1], "duplicate": lines[:3]+lines[2:],
              "unknown": [lines[0].replace("Quot.sound", "sorryAx")]+lines[1:]}
    with pytest.raises(ValueError, match="reset report"):
        check_reports("\n".join(broken[change]))
