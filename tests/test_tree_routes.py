"""Replay six height-six walks independently of the compressed search."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_clock_tools/checked"
TEXT = (HERE.parents[3] / "monograph/tree_routes.tex").read_text()


def replay(name, stock=10, filename="Both.v"):
    source = (HERE / filename).read_text()
    ms = list(map(int, re.search(name + r' : list nat := \[([^]]+)\]', source)[1].split(';')))
    held = set()
    result = [frozenset()]
    for v in ms:
        assert 0 <= v < 127
        assert v >= 63 or {2*v+1, 2*v+2} <= held
        held ^= {v}
        assert len(held) <= stock
        result.append(frozenset(held))
    return result


def local(held, side):
    # Drop the first turn after the leading one in a heap address.
    codes = [bin(v+1)[3:] for v in held if v]
    return sorted(int('1' + c[1:], 2)-1 for c in codes if c.startswith(side))


def test_visit():
    states = replay("reach6_10")
    assert len(states) == 403
    assert states[103] == {3}
    assert states[208] == {3, 5}
    assert states[323] == {3, 5, 6}
    assert all({5, 6} <= board for board in states[323:])
    assert local(states[400], '0') == [0, 1, 5, 13, 14, 30]
    assert states[401] == states[400] | {2}
    assert states[402] == states[401] | {0}
    assert '0,1,5,13,14,30' in TEXT
    assert '103+105+115+77+1+1=402' in TEXT


def test_same_places():
    states = replay("clean6_10")
    assert len(states) == 1002
    assert states[295] == {1}
    assert states[471] == {1, 2, 5, 6, 13, 14, 29, 61, 62}
    assert local(states[471], '1') == [0, 1, 2, 5, 6, 13, 29, 30]
    assert states[472] == states[471] | {0}
    assert states[662] == {0, 1}
    assert states[1001] == {0}
    assert all(1 in b for b in states[295:663])
    assert all(0 in b for b in states[472:])
    assert max(len(local(b, '1')) for b in states[295:472]) == 9
    assert max(len(local(b, '1')) for b in states[472:663]) == 8
    assert '0,1,2,5,6,13,29,30' in TEXT
    assert '295+176+1+190+339=1{,}001' in TEXT


def check_walk(boards, expected):
    for tick, occupied in expected.items():
        assert boards[tick] == set(occupied)


def test_eleven():
    boards = replay("clean6_11", 11, "Eleven.v")
    assert len(boards) == 784
    picture = [1, 2, 3, 4, 5, 6, 9, 21, 45, 46]
    assert ','.join(map(str, picture)) in TEXT
    assert '382+1+400=783' in TEXT
    assert '101&103&105&71&2&382' in TEXT
    assert '103&105&115&75&2&400' in TEXT
    check_walk(boards, {101: [3], 204: [3, 5], 309: [3, 5, 6],
                        380: picture[2:], 382: picture, 383: [0]+picture})
    back = [board - {0} for board in boards[383:][::-1]]
    assert all(0 in b for b in boards[383:])
    check_walk(back, {0: [], 103: [3], 208: [3, 5], 323: [3, 5, 6],
                      398: picture[2:], 400: picture})


def test_twelve():
    boards = replay("clean6_12", 12, "Twelve.v")
    assert len(boards) == 724
    picture = [1, 2, 4, 5, 6, 7, 8, 9, 21, 22, 46]
    assert ','.join(map(str, picture)) in TEXT
    assert '35+37+103+105+74+1=355' in TEXT
    assert '37+103+105+121+1=367' in TEXT
    assert '355+1+367=723' in TEXT
    prior = [v for v in picture if v != 2]
    check_walk(boards, {35: [8], 72: [8, 9], 175: [5, 8, 9], 280: [5, 6, 8, 9],
                        354: prior, 355: picture, 356: [0]+picture})
    assert all(0 in b for b in boards[356:])
    back = [board - {0} for board in boards[356:][::-1]]
    check_walk(back, {0: [], 37: [9], 140: [5, 9], 245: [5, 6, 9],
                      366: prior, 367: picture})
    # No move in the subtree of 8 before the final work on the left.
    root_code = bin(8+1)
    assert all(not bin(v+1).startswith(root_code) for b in back[:246] for v in b)


def test_printed_meetings():
    root = HERE.parents[3]
    for name in ("monograph.tex", "thiele_machine_math_spec.tex"):
        edition = (root / "monograph" / name).read_text()
        assert edition.count(r"\input{tree_routes.tex}") == 1
    paper = (root / "research/papers/room_time_erasure.tex").read_text()
    for stock, name, outward, home in (
        (10, "Both.v", 471, 529),
        (11, "Eleven.v", 382, 400),
        (12, "Twelve.v", 355, 367),
    ):
        boards = replay(f"clean6_{stock}", stock, name)
        picture = ",".join(map(str, sorted(boards[outward])))
        assert len(boards) == outward + home + 2
        assert boards[outward+1] == boards[outward] | {0}
        assert f"{stock}&{picture}&{outward}&{home}" in paper
        assert all(0 in b for b in boards[outward+1:])
        assert boards[-1] == {0}


def test_shorter_visits():
    # Each new clean subtree lets us put just its root on the shopping list.
    for stock, places, times, total in (
        (11, [14, 5, 3, 13], [37, 103, 105, 43], 369),
        (12, [10, 9, 8, 5, 7], [35, 37, 39, 105, 43], 344),
    ):
        boards = replay(f"reach6_{stock}", stock, "Visits.v")
        assert len(boards) == total + 1
        assert all(0 not in b for b in boards[:-1])
        assert boards[-1] == boards[-2] | {0}
        assert len(boards[-1]) == stock
        assert "&".join(map(str, places)) in TEXT
        assert "&".join(map(str, times)) in TEXT
        t = 0
        for top, price in zip(places, times, strict=True):
            before = boards[t]
            t += price
            assert boards[t] == before | {top}
            for b in boards[t-price:t+1]:
                assert before <= b
                assert all(bin(x+1).startswith(bin(top+1)) for x in b-before)
        if stock == 11:
            ten = replay("reach6_10")
            for a, b in zip(ten[323:401], boards[t:t+78], strict=True):
                assert a - {5, 6} == b - {5, 13, 14}
                assert {5, 13, 14} <= b
            t += 77
            assert boards[t] == {1, 3, 5, 9, 13, 14, 21, 22, 46}
            assert "37+103+105+43+77+3+1=369" in TEXT
        else:
            before = boards[t]
            for b in boards[t:t+77]:
                assert before <= b
                assert all(bin(x+1).startswith("0b111") for x in b-before)
            t += 76
            assert boards[t] == before | {13, 14, 29, 62}
            assert local(local(boards[t], "1"), "1") == [1, 2, 5, 14]
            assert "35+37+39+105+43+76+5+3+1=344" in TEXT
            for v in (4, 3, 1, 4, 3):
                assert boards[t+1] == boards[t] ^ {v}
                t += 1
        for v in (6, 2, 6, 0):
            assert boards[t+1] == boards[t] ^ {v}
            t += 1
        assert t == total
