"""Check printed clocks against labelled boards and the numbered clean walk."""
from collections import deque
from pathlib import Path
import re
import subprocess
import sys


MARK = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def test_numbered_foot():
    body = (MARK / "ShortFoot.v").read_text().split("list nat := [", 1)[1].split("].", 1)[0]
    steps = [int(x) for x in body.split(";")]
    board, paid = set(), []
    for tick, v in enumerate(steps, 1):
        assert 1 <= v <= 127
        if v < 64 and not {2*v, 2*v+1} <= board:
            assert v in board
            paid.append((tick, v))
        board ^= {v}
        assert len(board) <= 8
    assert (len(steps), board, paid) == (753, {1}, [(668, 62), (673, 2), (676, 6)])


def labelled(h, s, budget, back=0, cut=0):
    # No child exchanges, price pruning or time ordering assumptions.
    # Record every (numbered board, spent, phase) in a plain queue.
    size = 2**(h+1)-1
    moves = [(1 << i, 3 << (2*i+1) if i < size//2 else 0) for i in range(size)]
    queue = deque([(0, 0, False, 0)])
    seen = {(0, 0, False)}
    costs = [None]*(budget+1)
    while queue:
        b, e, after, t = queue.popleft()
        goal = (after and b == 0) if back else (b == 1)
        if goal:
            for i in range(e, budget+1):
                if costs[i] is None:
                    costs[i] = t - bool(back)
        if back and not after and b & 1 and b.bit_count() <= cut:
            if (b, e, True) not in seen:
                seen.add((b, e, True))
                queue.append((b, e, True, t+1))
        for bit, kids in moves:
            pay = kids & b != kids
            if pay and not b & bit:
                continue
            nxt = (b ^ bit, e + pay, after)
            if nxt in seen or nxt[1] > budget or nxt[0].bit_count() > (back if after else s):
                continue
            seen.add(nxt)
            queue.append((*nxt, t+1))
    return costs


def test_small_marked_graphs(tmp_path):
    exe = tmp_path / "clocks"
    subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror",
                    MARK / "clocks.cpp", "-o", exe], check=True)
    for args in [(2, 4, 2), (3, 5, 4), (3, 6, 4),
                 (2, 5, 2, 4, 2), (3, 5, 5, 5, 4), (3, 6, 3, 5, 1)]:
        result = subprocess.check_output([exe, *map(str, args)], text=True)
        assert [None if x == "-" else int(x)
                for x in re.findall(r"(?:clean|M)=(\d+|-)", result)] == labelled(*args)
    for args in [(6, 10, 2), (5, 7, 3, 6, 7), (5, 7, -1)]:
        assert subprocess.run([exe, *map(str, args)]).returncode == 2


def test_frontier_statistics(monkeypatch):
    monkeypatch.syspath_prepend(str(MARK))
    monkeypatch.chdir(MARK)
    import check_clocks
    import load

    check_clocks.summaries()
    rows = load.load()
    assert {k: max(v) for k, v in rows.items()} == check_clocks.CASES
    assert sum(map(len, rows.values())) == 225
    assert load.C(rows, 5, 12, 2) is None
    assert load.R(rows, 6, 9, 9, 3) is None
    assert load.R(rows, 5, 12, 12, 2) == 114
    assert [rows[6, 8][e]['clean'] for e in range(5)] == [load.INF]*3 + [753, 589]
    for table in rows.values():
        for key in ["reach", "clean"]:
            times = [r[key] for r in table.values() if r[key] < load.INF]
            assert all(a >= b for a, b in zip(times, times[1:]))
            assert all(a+c >= 2*b for a, b, c in zip(times, times[1:], times[2:]))
    one = subprocess.check_output([sys.executable, "test1.py"], text=True).splitlines()
    assert len(one) == 43 and all(" OK " in r for r in one)
    failures = subprocess.check_output([sys.executable, "testreach.py"], text=True).splitlines()
    assert [line.split()[:7] for line in failures if line.split()[2] != '0'] == [
        ['5', '10', str(e), 'act', str(t), 'split', str(t+2)]
        for e, t in enumerate((128, 118, 116), 1)]
