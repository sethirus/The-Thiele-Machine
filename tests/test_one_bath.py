"""Independent integer check in units of 1/15 probability and ln(2) energy."""
from itertools import permutations, product
from math import log

import pytest

from research.frame.check_one_bath import PROOFS, verify


STATES = list(product(range(2), repeat=3))
SECTORS = [[s for s in STATES if sum(s[1:]) == e] for e in range(3)]


def cycles():
    for choices in product(*(permutations(sector) for sector in SECTORS)):
        yield {x: y for group, order in zip(SECTORS, choices) for x, y in zip(group, order)}


def probabilities():
    for nums in product(range(6), repeat=4):
        if sum(nums) == 5:
            yield {(a, r, b): nums[2*a+r] * (1 if b else 2) for a, r, b in STATES}


def marginal(p, index):
    return sum(n for state, n in p.items() if state[index])


def entropy(counts):
    return -sum(n/15 * log(n/15) for n in counts if n)


def test_every_energy_preserving_permutation():
    moves = list(cycles())
    assert len(moves) == 96
    inputs = list(probabilities())
    assert len(inputs) == 56
    same_entropy_gain = independent_cases = 0
    for p in inputs:
        engine, before = marginal(p, 0), marginal(p, 1)
        initial = [sum(p[a, r, b] for b in range(2)) for a, r in product(range(2), repeat=2)]
        independent = initial[0]*initial[3] == initial[1]*initial[2]
        for move in moves:
            out = {move[s]: n for s, n in p.items()}
            if marginal(out, 0) != engine:
                continue
            after = marginal(out, 1)
            final = [sum(out[a, r, b] for b in range(2)) for a, r in product(range(2), repeat=2)]
            assert after - before == 5 - marginal(out, 2)
            assert (after-before)/15 * log(2) <= entropy(final) - entropy(initial) + 1e-13
            if abs(2*after-15) >= abs(2*before-15):
                if independent:
                    independent_cases += 1
                    assert after <= before
                elif after == 15-before and after > before:
                    same_entropy_gain += 1
    assert independent_cases > 0 and same_entropy_gain > 0


def test_conditional_swap():
    move = {(a, r, b): (a, r, b) if a else (a, b, r) for a, r, b in STATES}
    assert move in cycles()
    p = {(a, r, b): (3-a)*(2-b) if a == r else 0 for a, r, b in STATES}
    out = {move[s]: n for s, n in p.items()}
    assert [marginal(p, i) for i in range(3)] == [6, 6, 5]
    assert [marginal(out, i) for i in range(3)] == [6, 9, 2]


def test_assumption_drift_fails():
    reports = "".join("Axioms:\n" + "".join(a + " : Prop\n" for a in group) if group
                      else "Closed under the global context\n"
                      for row in PROOFS.values() for group in row.values())
    verify(reports)
    for altered in (reports.replace("Axioms:", "Axioms:\nUnproved : Prop", 1),
                    reports + "Closed under the global context\n", ""):
        with pytest.raises(ValueError):
            verify(altered)
