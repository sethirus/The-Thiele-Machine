"""Check the two failed space predictions directly on numbered boards."""
from pathlib import Path
import re

MARK = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def replay(h, moves):
    # No child symmetry, plan annotations or orbit encodings.
    size = (2 << h)-1
    placed = set()
    live = set()
    marks = peak = 0
    for v in moves:
        assert 1 <= v <= size
        ready = v > size//2 or {2*v, 2*v+1} <= live
        if v in live:
            marks += not ready
            live.remove(v)
        else:
            assert ready and v not in placed
            live.add(v)
            placed.add(v)
            peak = max(peak, len(live))
    assert live == {1} and len(placed) == size and len(moves) == 2*size-1
    return marks, peak


def test_both_power_predictions(monkeypatch):
    monkeypatch.syspath_prepend(str(MARK))
    from fastest import clean

    source = (MARK / "Earlier.v").read_text()
    for h, m, delta, stock, price in [(7, 5, 0, 15, 31), (8, 6, 1, 16, 60)]:
        assert h-m >= 2
        budget = (1 << m)-1+delta
        predicted = (2 << (h-m)) + 2*m - 1 - 2*delta
        assert stock < predicted == 17
        assert price <= budget
        text = source.split(f"Definition toggles{h} : list nat := [", 1)[1].split("].", 1)[0]
        play = list(map(int, re.findall(r"\d+", text)))
        assert clean(h, stock) == (price, play)
        assert replay(h, play) == (price, stock)


def test_check_small_stocks_and_budgets(monkeypatch):
    monkeypatch.syspath_prepend(str(MARK))
    from fastest import clean
    from load import load

    for h in range(1, 9):
        assert clean(h, h+1) is None
        size = (2 << h)-1
        for stock in {h+2, max(h+2, size-1), size}:
            price, play = clean(h, stock)
            marks, peak = replay(h, play)
            assert marks == price and peak <= stock
            if stock == size:
                assert marks == 0
            else:
                assert marks*(stock-1) >= size-stock
                assert (1 << h) <= marks*stock <= 24*(1 << h)

    checked = 0
    for (h, stock), rows in load(MARK / "out4").items():
        price, play = clean(h, stock)
        marks, peak = replay(h, play)
        assert marks == price and peak <= stock
        for allowed, row in rows.items():
            checked += 1
            assert (price <= allowed) == (len(play) == row["clean"])
    assert checked == 225
