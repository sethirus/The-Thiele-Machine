"""Counterexamples at the observation boundaries of Chapter 23."""

from itertools import product


def observe(table, state, buttons):
    # Table entry = destination, charge. The display is the low bit.
    report = [(state % 2, 0)]
    for button in buttons:
        state, fee = table[state][button]
        report.append((state % 2, report[-1][1] + fee))
    return report


def test_full_code_and_replay_agree_while_the_display_fails():
    # Four starts with two possible readings. One control can reveal the high bit.
    table = [[(s, 0), (s // 2, 1)] for s in range(4)]
    for s in range(4):
        for commands in product(range(2), repeat=6):
            once = observe(table, s, commands)
            replayed = [observe(table, s, commands[:k])[-1] for k in range(len(commands)+1)]
            assert once == replayed
    assert observe(table, 0, []) == observe(table, 2, [])
    assert observe(table, 0, [1]) != observe(table, 2, [1])


def test_equal_displays_and_total_can_hide_intermediate_charges():
    table = [[(1, 0), (1, 0)], [(0, 1), (0, 1)],
             [(3, 1), (3, 1)], [(2, 0), (2, 0)]]
    a, b = (observe(table, s, [0, 1]) for s in (0, 2))
    assert [x for x, _ in a] == [x for x, _ in b]
    assert a[-1] == b[-1]
    assert a[1] != b[1]


def test_first_stop_does_not_require_pressing_an_empty_table():
    # Every deterministic partial rule on three states, including immediate
    # halt and cycles. Read the work at the first stop, before any extra tick.
    for rule in product([None, 0, 1, 2], repeat=3):
        for start in range(3):
            path = []
            state = start
            while state not in path and rule[state] is not None:
                path.append(state)
                state = rule[state]
            expected = None if state in path else (len(path), state)
            state, up, bill = start, False, 0
            hits = []
            for j in range(7):
                assert (up, bill) == (j > 0, j)
                if rule[state] is None:
                    hits.append((j, state))
                else:
                    state = rule[state]
                up, bill = True, bill+1
            assert (hits[0] if hits else None) == expected
            assert all(out == expected[1] for _, out in hits)


def test_hidden_check_survives_a_full_tape_trace():
    # If check is a separate command, an arbitrary matching prefix of
    # base work gives the same movie. An explicit receipt can distinguish it.
    def run(commands):
        tape, up, bill = [0], False, 0
        for action in commands:
            if action == "check":
                up = up or tape[-1] == 1
                bill += 1
            else:
                tape.append(1 - tape[-1])
        return tape, up, bill

    for length in range(1, 16, 2):
        base = ["flip"] * length
        normal = run(base)
        checked = run(base + ["check"])
        assert normal[0] == checked[0]
        assert normal[1:] == (False, 0)
        assert checked[1:] == (True, 1)
