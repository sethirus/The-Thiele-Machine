"""The closed split is compared with arbitrary cut orders and numbered plays."""
import pytest

from research.uncomputation.tree_marks import cut_price, greedy


def replay(h, s, trace):
    n = (2 << h) - 1
    assert len(trace) == 2*n - 1
    used, live, marks = set(), set(), 0
    for node in trace:
        assert 1 <= node <= n
        legal = 2*node > n or {2*node, 2*node+1} <= live
        if node in live:
            live.remove(node)
            marks += int(not legal)
        else:
            assert legal and node not in used
            used.add(node)
            live.add(node)
            assert len(live) <= s
    assert live == {1} and len(used) == n
    return marks


def test_all_printed_comparisons():
    count = 0
    for h in range(2, 13):
        for s in range(h+2, min(2 << h, 65)):
            p = greedy.price(h, s)
            assert p == cut_price.minimum(h, s)
            assert max(1, p) == cut_price.crossed(h, s)
            count += 1
    assert count == 476


def test_shorter_top_limits():
    for h in range(1, 8):
        for s in range(h+2, 25):
            for r in range(2, (s+1)//2+1):
                assert greedy._cost(h, s, r) == cut_price.minimum(h, s, 2*r-1)


def test_numbered_plays():
    for h in range(2, 13):
        n = (2 << h) - 1
        for s in {*range(h+2, min(65, n+1)), n//2, n-1, n, n+1, 2*n}:
            if s < h+2:
                continue
            p = greedy.price(h, s)
            assert replay(h, s, greedy.play(h, s)) == p
            assert replay(h, s, greedy.play(h, s, require_split=True)) == max(1, p)


def test_boundaries():
    for h, s in [(0, 1), (1, 3)]:
        assert replay(h, s, greedy.play(h, s)) == 0
        with pytest.raises(ValueError):
            greedy.play(h, s, require_split=True)
    for h, s in [(-1, 5), (0, 0), (1, 2), (8, 9)]:
        with pytest.raises(ValueError):
            greedy.play(h, s)
    assert greedy.price(133, 135) == 376205995001444507797161856067087624787
