"""Keep the passing fact, historical bit and number of possible finishes separate."""

from itertools import product


def test_check_time():
    # A permanent historical mark survives a later edit. A pending check cannot.
    def run(word):
        value = checked = raised = False
        for action in word:
            if action == "write":
                value = not value
                checked = False
            elif action == "check":
                checked = value
            elif action == "raise" and checked:
                raised = True
        return value, raised

    assert run(["write", "check", "raise", "write"]) == (False, True)
    assert run(["write", "check", "write", "raise"]) == (False, False)
    for word in product(("write", "check", "raise"), repeat=6):
        _, flag = run(word)
        # Independent description in terms of stretches between writes.
        parts = "".join({"write": "|", "check": "c", "raise": "r"}[x] for x in word).split("|")
        assert flag == any("cr" in interval for interval in parts[1::2])


def test_finish_count():
    for length in range(9):
        histories = list(product((False, True), repeat=length))
        def read(bits):
            return tuple(bits[j] for j in range(length))

        assert len({read(row) for row in histories}) == 2**length
        if length >= 2:
            assert len({any(row) for row in histories}) < len(histories)
        # Keeping a reversible copy costs room even when it merges no two starts.
        pairs = [(x, tuple(a ^ b for a, b in zip(x, y))) for x in histories for y in histories]
        assert len(set(pairs)) == len(pairs)
