"""Check the proposed LEVERS construction. General minimality needs a proof."""

import pytest


@pytest.mark.parametrize("horizon", range(1, 11))
def test_commuting_box_with_a_hidden_swap(horizon):
    t = horizon
    z = ("z", 0)
    a, b = ("x", 0), ("d", 0)
    readings = {a: 1, ("y", 0): 1, b: 2}
    left, right = {z: z}, {z: z}
    for i in range(t):
        for row, other in (("x", "y"), ("y", "x")):
            left[row, i] = (row, i + 1) if i + 1 < t else ("d", t)
            right[row, i] = other, i
    for i in range(t + 1):
        left["d", i] = "d", i
        right["d", i] = "d", min(t, i + 1)

    states = set(left)
    assert len(states) == 3 * t + 2
    assert right[a] != a and right[right[a]] == a and left[b] == b
    for s in states:
        digit = readings.get(s, 0)
        assert readings.get(left[s], 0) == (0 if digit == 1 else digit)
        assert readings.get(right[s], 0) == (0 if digit == 2 else digit)
        assert left[right[s]] == right[left[s]]

    reachable = {z, a, b}
    for _ in range(t):
        next_states = set(reachable)
        for lever in (left, right):
            finishes = {lever[s] for s in reachable}
            assert len(finishes) == len(reachable)
            next_states.update(finishes)
        reachable = next_states
    assert reachable == states
