"""Cross-check the graph proof with raw buttons, including ineffective presses."""
from itertools import product
from math import inf


def boards():
    # The final vertex is a sink. Include cycles elsewhere and unreachable targets.
    for n in range(1, 5):
        edges = [(u, v) for u in range(n - 1) for v in range(n) if u != v]
        for flags in product((False, True), repeat=len(edges)):
            deps = [0] * n
            for use, (u, v) in zip(flags, edges):
                if use:
                    deps[v] |= 1 << u
            for room in range(n + 1):
                yield deps, room


def step(deps, room, state, copy):
    occupied, sign = state
    for i, need in enumerate(deps):
        b = 1 << i
        changed = occupied ^ b
        can = occupied & need == need and changed.bit_count() <= room
        yield (changed if can else occupied, sign), 0
        yield (occupied & ~b, sign), 1
    target = 1 << (len(deps) - 1)
    if not sign and occupied & target:
        yield (occupied if copy else occupied ^ target, True), 1
    else:
        yield state, 1


def times(deps, room, copy, budget):
    target = 1 << (len(deps) - 1)
    start = (0, False)
    result = [inf] * (budget + 1)
    reach = [inf] * (budget + 1)
    clean = [inf] * (budget + 1)
    # Retain a state only when we have not reached it earlier at equal or lower cost.
    cost = {start: 0}
    frontier = {start: 0}
    tick = 0
    while frontier:
        new = {}
        for state, paid in frontier.items():
            if state == (0, True):
                result[paid] = min(result[paid], tick)
            if not state[1] and state[0] & target:
                reach[paid] = min(reach[paid], tick)
                if state[0] == target:
                    clean[paid] = min(clean[paid], tick)
            for nxt, price in step(deps, room, state, copy):
                total = paid + price
                if total < cost.get(nxt, budget + 1):
                    new[nxt] = cost[nxt] = total
        frontier = new
        tick += 1
    for arr in (result, reach, clean):
        for j in range(1, len(arr)):
            arr[j] = min(arr[j], arr[j - 1])
    return result, reach, clean


def test_copy_and_move():
    count = 0
    for deps, room in boards():
        count += 1
        move, _, _ = times(deps, room, False, 5)
        copy, _, _ = times(deps, room, True, 5)
        assert move[0] == copy[0] == inf
        assert copy == [t + 1 for t in move]
    assert count == 2 + 6 + 64 + 2560


def test_free_and_paid_return():
    paid_cases = 0
    for deps, room in boards():
        move, reach, clean = times(deps, room, False, 5)
        copy, _, _ = times(deps, room, True, 5)
        assert move[1] == 2 * reach[0]
        assert copy[1] == 2 * reach[0] + 1
        for m in range(5):
            assert move[m+1] <= clean[m] + 1
            assert copy[m+1] <= clean[m] + 2
        if reach[0] == inf:
            r = next((i for i, t in enumerate(reach) if t != inf), None)
            if r is not None:
                paid_cases += 1
            for m in range(5):
                if r is None or m <= r:
                    assert move[m+1] == copy[m+1] == inf
    assert paid_cases > 0


def prices(slots):
    current = [1]
    yield current
    for _ in range(1, slots):
        older = current
        # Merge heads of the two sorted lists. The second list depends on
        # the part of the new list already known.
        current = [1]
        i, j = 1, 0
        while len(current) < 2 * len(older):
            if i < len(older) and (j == len(older) or older[i] <= current[j] + older[j]):
                current.append(older[i])
                i += 1
            else:
                current.append(current[j] + older[j])
                j += 1
        yield current


def strip(n, s, m):
    return times([0] + [1 << i for i in range(n-1)], s, False, m)


def test_reach_prices():
    for s in range(1, 5):
        rows = list(prices(s))
        for m in range(3):
            paid = [2, *rows[-2][1:]] * m if s > 1 else []
            tags = sorted(sum(rows, []) + paid)
            assert len(tags) == (2**s - 1 + len(paid))
            assert sum(x <= 2 for x in tags) == s * (s+1) // 2 + m * (s-1)
            for n in range(1, min(len(tags) + 2, 15)):
                assert strip(n, s, m)[1][m] == (sum(tags[:n]) if n <= len(tags) else inf)


def test_clean_prices():
    for s in range(1, 5):
        rows = list(prices(s))
        for m in range(3):
            paid = [2, *rows[-2][1:]] * m if s > 1 else []
            tags = sorted(rows[-1] + paid)
            for n in range(1, min(len(tags) + 2, 15)):
                assert strip(n, s, m)[2][m] == (sum(tags[:n]) if n <= len(tags) else inf)


def test_deadline_changes():
    assert strip(3, 2, 2)[0] == [inf, 8, 6]
    moves, _, clean = strip(12, 4, 4)
    assert moves[1:] == [48, 34, 28, 24]
    assert clean[:4] == [inf, 35, 27, 23]
    for t in range(34, 50):
        cost = next(m for m in range(4) if moves[m+1] <= t)
        slot = next(m for m in range(4) if clean[m] < t)
        assert slot - cost == int(t < 36 or t >= 48)


def input_clock(n, slots, copy, external):
    # Occupancy zero is the input. It has no placing or free lifting button.
    start = (1, False)
    costs = {start: 0}
    layer = {start: 0}
    tick = 0
    times_by_bill = [inf] * (n+3)
    while layer:
        following = {}
        for (board, kept), paid in layer.items():
            if not board and kept:
                times_by_bill[paid] = min(times_by_bill[paid], tick)
            buttons = []
            for i in range(n+1):
                bit = 1 << i
                if board & bit:
                    buttons.append(((board ^ bit, kept), 1))
                if i and board & (bit >> 1):
                    buttons.append(((board ^ bit, kept), 0))
            if board & (1 << n) and not kept:
                buttons.append(((board if copy else board ^ (1 << n), True), 1))
            for state, price in buttons:
                count = (state[0] >> int(external)).bit_count()
                if count <= slots and paid + price < costs.get(state, len(times_by_bill)):
                    following[state] = costs[state] = paid + price
        tick += 1
        layer = following
    return [min(times_by_bill[:j+1]) for j in range(len(times_by_bill))]


def test_input_location():
    for n, s, copy in product(range(1, 10), range(1, 5), (False, True)):
        outside = input_clock(n, s, copy, True)
        inside = input_clock(n, s, copy, False)
        glued = times([0] + [1 << i for i in range(n-1)], s, copy, n+1)[0]
        assert outside == [inf] + [t+1 for t in glued]
        if s == 1:
            assert all(t == inf for t in inside)
        else:
            q = 2**(s-2)
            expected = 2 + (max(0, n-(2*q-1))+q-1)//q
            assert next(b for b, t in enumerate(inside) if t < inf) == expected
    assert input_clock(4, 3, False, False)[3] == 9
    assert input_clock(4, 3, True, False)[3] == 10
