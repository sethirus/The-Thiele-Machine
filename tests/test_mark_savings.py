"""Replay each placement, lift and paid mark independently of the price proof."""
import pytest

from research.uncomputation.tree_marks.three import schedule


def play(h, s, e):
    n = (2 << h)-1
    live = set()
    cost = 0
    moves = schedule(h, s, e)
    for v in moves:
        assert 1 <= v <= n
        ready = 2*v > n or {2*v, 2*v+1} <= live
        if v in live:
            live.remove(v)
            cost += int(not ready)
        else:
            assert ready
            live.add(v)
            assert len(live) <= s
    assert cost == min(5 if s == 1 << (h-1) else 4, e)
    assert live == {1}
    return len(moves)


def test_all_mark_savings():
    runs = 0
    for h in range(4, 12):
        b = 1 << (h-1)
        n = 4*b-1
        stocks = range(b+1, n+2) if h <= 7 else [
            b+1, b+2, b+3, 2*b-2, 2*b-1, 2*b, 2*b+1, n-1, n, n+1]
        for s in stocks:
            gaps = [max(0, n-s), max(0, 4*b-2*s, 2*b+1-s),
                    max(0, 2*b-1-s)+max(0, b+3-s), max(0, b+3-s), 0, 0]
            lengths = [play(h, s, e) for e in range(6)]
            runs += len(lengths)
            assert lengths == [2*n-1+2*x for x in gaps]
            savings = [a-b for a, b in zip(lengths, lengths[1:])]
            assert savings == sorted(savings, reverse=True)
    assert runs == 2400


def test_reject_outside():
    for args in [(3, 7, 0), (6, 31, 3), (5, 17, -1)]:
        with pytest.raises(ValueError):
            schedule(*args)


def test_last_wide_stock():
    for h in range(5, 13):
        b = 1 << (h-1)
        gaps = [3*b-1, 2*b, b+2, 4, 1, 0, 0]
        lengths = [play(h, b, e) for e in range(7)]
        assert lengths == [8*b-3+2*x for x in gaps]
        savings = [a-c for a, c in zip(lengths, lengths[1:])]
        assert savings == sorted(savings, reverse=True)
