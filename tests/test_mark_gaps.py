"""Direct set counts and boundary checks for the marked clean clock."""
from pathlib import Path
import subprocess
import sys


MARK = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def test_cut_sets(monkeypatch):
    # Enumerate actual sets of paid internal sites, without merging subtrees
    # with equal summaries. A paid site is counted in its own group and
    # again as the endpoint of the group above.
    monkeypatch.syspath_prepend(str(MARK))
    from psi import psi_table
    from load import load

    data = load(MARK / "out4")
    for h in range(1, 5):
        stocks = {s: max(rows) for (k, s), rows in data.items() if k == h}
        stocks.update({1: 3, (2 << h) - 1: 3})
        best = {s: [10**6]*(m+1) for s, m in stocks.items()}
        for bits in range(1 << ((1 << h)-2)):
            m = bits.bit_count()
            if m > max(stocks.values()):
                continue
            closed = {1} | {v for v in range(2, 1 << h) if bits >> (v-2) & 1}
            sizes = dict.fromkeys(closed, 1)
            for v in range(2, 2 << h):
                u = v // 2
                while u not in closed:
                    u //= 2
                sizes[u] += 1
            assert sum(sizes.values()) == (2 << h)-1+m
            for s, xs in best.items():
                if m < len(xs):
                    xs[m] = min(xs[m], sum(max(0, z-s) for z in sizes.values()))
        for s, xs in best.items():
            assert psi_table(h, s, len(xs)-1) == [min(xs[:i+1]) for i in range(len(xs))]


def test_exact_splice_premises(monkeypatch):
    monkeypatch.syspath_prepend(str(MARK))
    from load import load, C, R, INF

    data = load(MARK / "out4")
    eligible = tested = 0
    for (h, s), rows in data.items():
        a = 1 << h
        n = 2*a-1
        lower = 2*n-1 + 2*max(0, 2*a-2*s, a+1-s)
        assert rows[0]["clean"] >= rows[1]["clean"] >= lower
        if h < 3:
            continue
        tested += 1
        child = a-1
        clean = C(data, h-1, s)
        visit = R(data, h-1, s-1, s-2)
        assert rows[1]["clean"] == min(INF, clean + 2*visit + 2)
        if (clean == 2*child-1 + 2*max(0, child-s)
                and visit == 2*child-min(child, s-2)):
            eligible += 1
            assert rows[1]["clean"] == lower
    assert (eligible, tested) == (37, 43)
    assert data[3, 8][1]["clean"] == 31
    assert C(data, 3, 15) == 29


def test_all_lower_bound_tables():
    output = subprocess.check_output([sys.executable, "-B", MARK / "zone_cases.py"], text=True)
    assert output.count("Example lower_") == 46
    assert output.count("Example interval_") == 26
    assert output.count("Print Assumptions") == 72
    assert "apply (result 6 8 33 " in output
