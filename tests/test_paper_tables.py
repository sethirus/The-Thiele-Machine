"""Read the tables as typeset, separately from the proofs of optimality."""
from decimal import Decimal as D, localcontext
from itertools import product
from pathlib import Path
import re

from research.frame.check_strip_layers import prices

PAPERS = Path(__file__).resolve().parents[1] / "research/papers"


def displays(name):
    source = (PAPERS / (name + ".tex")).read_text()
    return re.findall(r"\\begin\{(?:array|tabular)\}\{[^}]*\}(.*?)\\end\{(?:array|tabular)\}",
                      source, re.S)


def numbers(text):
    return list(map(int, re.findall(r"\d+", text)))


def test_quantum_rows_include_reserve():
    table, = displays("sealed_dephasing")
    with localcontext() as ctx:
        ctx.prec = 50
        a = (1-2*D("0.01"))**2
        actual = re.findall(r"(\d\.\d+) & (\d\.\d+) & ([\d,]+) & ([\d,]+)", table)
        expected = []
        for f in map(D, ["0.90", "0.99"]):
            loss = 1 + (f*f.ln() + (1-f)*(1-f).ln())/D(2).ln()
            rate = (1-a)*loss/a
            expected.append((str(f), f"{rate:.6f}", f"{int(1001/rate):,}",
                             f"{int((1001-loss)/rate):,}"))
        assert actual == expected


def test_tree_and_mark_tables():
    _, marks, clocks, thresholds, meeting, costs, _, _, triangle, again = displays("room_time_erasure")
    assert numbers(marks) == [1,4,5,6,35,36,66,67,133,0,1,5,4,3]
    assert numbers(again) == [1,4,0,5,1,6,35,5,36,66,4,67,133,3]
    assert numbers(triangle) == list(range(21))
    assert numbers(thresholds) == [*range(1,10), 3,4,6,8,13,18,26,36,52,
                                   1,1,3,5,7,9,13,19,27,37,53]
    rows = []
    for line in clocks.splitlines():
        fields = re.findall(r"\d+|--", line)
        if fields:
            assert len(fields) in (4, 8)
            rows.extend(tuple(-1 if f == "--" else int(f) for f in fields[i:i+4])
                        for i in range(0, len(fields), 4))
    assert sorted(rows) == [
        (1,3,3,5), (2,4,10,-1), (2,5,9,17), (3,5,29,-1), (3,6,24,53), (3,7,23,45),
        (4,6,84,-1), (4,7,63,155), (4,8,54,115), (4,9,53,105), (5,8,190,429),
        (5,9,161,339), (5,10,140,295), (5,11,125,261), (5,12,116,241), (5,13,113,225),
        (6,9,531,-1), (6,10,402,1001)]
    for line, total in zip([x for x in meeting.splitlines() if x[:1].isdigit()],
                           (1001, 783, 723), strict=True):
        slots, *card, out, back = numbers(line)
        assert len(set(card)) == len(card) == slots-1
        assert {1,2} <= set(card) and 0 not in card
        assert out + 1 + back == total
    assert [numbers(line)[-1] for line in costs.splitlines() if line.count("&") == 2
            and numbers(line)] == [316,724,634,678,362,366]


def test_register_clock_and_pass_tables():
    clock, _, _, _, _, _, passes, play, _, _ = displays("room_time_erasure")
    assert numbers(clock) == [29,30,31, *(sum(prices(5,0)[:n]) for n in (29,30,31)),89,97,105]
    moves = re.findall(r"\((\d+),(\d+)\)", play)
    assert len(moves) == 89
    rows = [set() for _ in range(5)]
    for tick, (reg, node) in enumerate(moves, 1):
        i, j = int(reg)-1, int(node)
        assert 0 <= i < 5 and 1 <= j <= 31
        assert j == 1 or {j-1} in rows[:i]+rows[i+1:]
        if tick == 89:
            assert rows[i] == {29,15} and j == 15
        rows[i] ^= {j}
        assert ({29} in rows) == (tick == 89)
    columns = [numbers(x) for x in re.findall(r"\([\d,]+\)", passes)]
    assert len(columns) == 6 and all(sorted(c) == [0,1,2] for c in columns)
    ends = []
    for bits in product((0,1), repeat=3):
        q = 0
        for b, table in zip(bits*2, columns, strict=True):
            if b:
                q = table[q]
        ends.append(q)
    assert ends == [0,2,1,1,2,1,2,2]
