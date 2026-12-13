"""Small independent witnesses for the arbitrary-state handoff proofs."""
from itertools import product

from monograph.checks.ch16_reusable_drawer import forever, incoming


def test_bad_check_and_blank_paper():
    # A trusted report about which test ran says nothing about the omitted pair.
    bad = (1, 4, 3)
    assert bad[0] <= bad[1] and bad[1] > bad[2]
    for n in range(6):
        rows = list(product((0, 1), repeat=n))
        starts = set(product(rows, repeat=2))
        def turn(choices, old):
            return choices, tuple(c ^ b for c, b in zip(choices, old))

        copied = {turn(*start) for start in starts}
        assert copied == starts
        assert all(turn(*turn(*start)) == start for start in starts)
        assert all(turn(choices, (0,) * n) == (choices, choices) for choices in rows)
        # Clearing the switches as well would merge the two rows with equal slips.
        assert len({slip for _, slip in copied}) == 2**n


def test_exchange_cards():
    # Use visible results and upper destinations, including the empty menu.
    # Compare with the greatest two-way matching after deleting bad pairs.
    states = tuple(product(range(2), repeat=2))
    together = {(s, t) for s, t in product(states, repeat=2) if s[1] == t[1]}
    options = ((), ((0, (0, 0)),), ((0, (1, 0)),), ((1, (0, 0)),),
               ((0, (0, 1)),), ((0, (0, 0)), (0, (1, 1))))
    for rows in product(options, repeat=4):
        step = dict(zip(states, rows))
        observed = {s: {(a, v) for a, (_, v) in row} for s, row in step.items()}
        expected = all(observed[s] == observed[t] for s, t in together)
        pairs = together.copy()
        while True:
            good = {(s, t) for s, t in pairs
                    if all(any(b == a and (u, v) in pairs for b, v in step[t])
                           for a, u in step[s])}
            previous = pairs
            pairs = good & {(t, s) for s, t in good}
            if pairs == previous:
                break
        assert (pairs == together) == expected


def test_capacity_from_arrival_packing():
    # Allocate individual arrival slips. Use no Fourier-Motzkin elimination
    # or divide-and-round routine. Include dead ends and parallel buttons.
    boards = ((), (0,), (1,), (2,), (1, 1), (0, 2), (1, 2))
    for graph in product(boards, repeat=3):
        for k in (1, 2, 3):
            exact = forever(incoming(graph), 0, k)
            for width in (1, 2, 3):
                now = (1, 0, 0)
                seen = set()
                while max(now) <= width and now not in seen:
                    seen.add(now)
                    piles = [[], [], []]
                    for source, count in enumerate(now):
                        for _ in range(count):
                            for end in graph[source]:
                                if not piles[end] or piles[end][-1] == k:
                                    piles[end].append(0)
                                piles[end][-1] += 1
                    now = tuple(map(len, piles))
                assert (now in seen) == (exact is not None and exact[0] <= width)
