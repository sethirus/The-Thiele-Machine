"""Source controls and an independent finite check of the stable cores."""
from itertools import product

import pytest

from research.frame.record_sources import machines


def test_receipts_and_mutations(monkeypatch):
    machines.evidence()
    with pytest.raises(ValueError, match="scan changed"):
        machines.pages("numbers", b"another file")
    monkeypatch.setitem(machines.SCANS, "numbers", machines.SCANS["snapshots"])
    with pytest.raises(ValueError, match="Scan or page"):
        machines.evidence()


def test_yes_and_no_are_separate_stable_cores():
    states = frozenset(range(3))
    sets = [frozenset(i for i in states if mask >> i & 1) for mask in range(8)]
    differs = False
    for arrows in product(sets, repeat=3):
        future = [arrows[i] | {i} for i in states]
        for mid in states:
            future = [a | future[mid] if mid in a else a for a in future]
        stable = [p for p in sets if all(future[i] <= p for i in p)]
        for q in sets:
            yes = frozenset(i for i in states if future[i] <= q)
            no = frozenset(i for i in states if not future[i] & q)
            assert yes == frozenset().union(*(p for p in stable if p <= q))
            assert no == frozenset().union(*(p for p in stable if not p & q))
            assert yes in stable and no in stable
            assert yes | no == {i for i in states if all(
                (i in q) == (j in q) for j in future[i])}
            assert (q in stable) == (yes == q)
            differs |= bool(yes and q not in stable)
            for i in states:
                for j in arrows[i]:
                    assert (i not in future[j]) == (future[j] < future[i])
    assert differs
