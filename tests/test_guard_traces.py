"""Compare the Chapter 16 results with histories, including skipped chances."""

from itertools import product


def test_rounds_with_arbitrary_hidden_choices():
    # Choose any later bit mask twice per round, even if the same visible
    # state took a different step on an earlier round. No fixed update law.
    for width in range(4):
        masks = range(1 << width)
        later = {x: [y for y in masks if x & y == x] for x in masks}
        best = 0
        for allowed in product((False, True), repeat=len(masks)):
            frontier = {(x, 0) for x in masks}
            for _ in range(4):
                frontier = {(z, u+allowed[y]) for x, u in frontier
                            for y in later[x] for z in later[y] if not allowed[z]}
                for _, u in frontier:
                    assert 2*u <= width+1
                    best = max(u, best)
        assert best == (width+1)//2


def test_every_start_and_fresh_label():
    for start in ("clean", "stale"):
        for events in product(("clean", "stale", "check", "ask"), repeat=6):
            value, version, ticks = start, 0, set()
            for event in events:
                if event in ("clean", "stale"):
                    version += 1
                    value = event
                elif event == "check" and value == "clean":
                    ticks.add(version)
                assert all(i <= version for i in ticks)
                if version in ticks:
                    assert value == "clean"


def test_wrap_and_toggle():
    x, version = 0, 0
    ticks = {version} if x % 2 == 0 else set()
    for x in (1, 3):
        version = (version+1) % 2
    assert version in ticks and x % 2 == 1
    def write(value, mark):
        return 1 - value, False

    def check(value, mark):
        return value, mark or value == 1

    assert write(0, False) != write(1, False)
    assert write(0, False) == write(0, True) == (1, False)
    assert check(1, False) == check(1, True) == (1, True)


def test_one_bit_per_passing_value():
    for k in range(9):
        settings = {}
        for profile in product((0, 1), repeat=k):
            bits = sum(on << j for j, on in enumerate(profile))
            assert tuple((bits >> j) & 1 for j in range(k)) == profile
            settings[bits] = profile
        assert len(settings) == 2**k
