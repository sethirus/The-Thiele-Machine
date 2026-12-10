"""Exact count of persistent settings under the finite-board rules of row 63f.

Run without arguments for checks. Example (a crossing that can happen once):
    python ch16_reusable_drawer.py --board '[[0,1],[1]]' --limit 1 --ticks 10
The JSON lists outgoing destinations, including parallel arrows. The clock and
current stop are visible; a slip disappears after each step.
"""
import argparse
from fractions import Fraction
from functools import reduce
from itertools import product
import json
from math import gcd, lcm


def incoming(outgoing):
    result = [[] for _ in outgoing]
    for source, destinations in enumerate(outgoing):
        for dest in destinations:
            if type(dest) is not int or not 0 <= dest < len(result):
                raise ValueError("destination outside the board")
            result[dest].append(source)
    return result


def advance(pred, counts, cap):
    return tuple((sum(counts[u] for u in row) + cap - 1) // cap for row in pred)


def start_counts(pred, start):
    if not 0 <= start < len(pred):
        raise ValueError("start outside the board")
    return tuple(int(v == start) for v in range(len(pred)))


def recurring_support(pred, initial):
    # Support advances independently of the positive merge cap.
    order = []
    seen = {}
    mask = initial
    while mask not in seen:
        seen[mask] = len(order)
        order.append(mask)
        mask = tuple(int(any(mask[u] for u in row)) for row in pred)
    return {v for v in range(len(pred)) if any(s[v] for s in order[seen[mask]:])}


def rational_solution(rows, variables):
    """Each integer row means coefficients dot x + constant >= 0."""
    if variables == 0:
        return () if all(r[0] >= 0 for r in rows) else None
    lower = [r for r in rows if r[0] > 0]
    upper = [r for r in rows if r[0] < 0]
    reduced = {r[1:] for r in rows if r[0] == 0}
    for lo in lower:
        for hi in upper:
            row = tuple(lo[0] * h - hi[0] * l for l, h in zip(lo[1:], hi[1:]))
            divisor = reduce(gcd, row, 0) or 1
            reduced.add(tuple(x // divisor for x in row))
    rest = rational_solution(reduced, variables - 1)
    if rest is None:
        return None

    def bound(row):
        other = sum((a * x for a, x in zip(row[1:-1], rest)), row[-1])
        return -Fraction(other) / row[0]

    x = max(map(bound, lower)) if lower else min(map(bound, upper), default=Fraction(0))
    return (x,) + rest


def forever(pred, start, cap):
    if type(cap) is not int or cap < 1:
        raise ValueError("positive integer merge limit required")
    count = start_counts(pred, start)
    live = sorted(recurring_support(pred, count))
    rows = []
    for v in live:
        rows.append(tuple(int(u == v) for u in live) + (-1,))
        rows.append(tuple(cap * int(u == v) - pred[v].count(u) for u in live) + (0,))
    solution = rational_solution(rows, len(live))
    if solution is None:
        return None
    scale = lcm(*(x.denominator for x in solution))
    weights = [0] * len(pred)
    for v, x in zip(live, solution):
        weights[v] = int(scale * x)
    assert all(weights[v] >= 1 for v in live)
    assert all(sum(weights[u] for u in row) <= cap * weights[v] for v, row in enumerate(pred))
    seen = set()
    peak = 0
    while count not in seen:
        seen.add(count)
        peak = max(peak, max(count))
        count = advance(pred, count, cap)
    return peak, weights


def check():
    # Independent finite-horizon optimum: enumerate every possible table of
    # reachable bucket counts, including nonminimal assignments. For b arrivals
    # each number of nonempty buckets from ceil(b/K) to b is attainable.
    cases = 0
    for multiplicities in product(range(3), repeat=4):
        board = [[v for v in range(2) for _ in range(multiplicities[2*u+v])]
                 for u in range(2)]
        pred = incoming(board)
        for start, cap in product(range(2), (1, 2, 3)):
            minimum = start_counts(pred, start)
            feasible = {minimum}
            for _ in range(3):
                following = set()
                for vector in feasible:
                    choices = []
                    for row in pred:
                        arrivals = sum(vector[u] for u in row)
                        choices.append([w for w in range(arrivals+1) if cap*w >= arrivals])
                    following.update(product(*choices))
                feasible = following
                minimum = advance(pred, minimum, cap)
                assert minimum in feasible
                assert all(all(a <= b for a, b in zip(minimum, x)) for x in feasible)
            # Independently decide a particular sized drawer by repetition or
            # overflow and compare with the unlimited-time decision.
            result = forever(pred, start, cap)
            for width in (1, 3, 7):
                x = start_counts(pred, start)
                seen = set()
                while max(x) <= width and x not in seen:
                    seen.add(x)
                    x = advance(pred, x, cap)
                assert (max(x) <= width) == (result is not None and result[0] <= width)
            cases += 1
    assert forever(incoming([[0, 0]]), 0, 1) is None
    assert forever(incoming([[0, 0]]), 0, 2)[0] == 1
    assert forever(incoming([[0, 1], [1]]), 0, 1) is None
    assert forever(incoming([[0, 1], [1]]), 0, 2)[0] == 1
    assert forever(incoming([[1, 1, 1], [1]]), 0, 1)[0] == 3
    assert forever(incoming([[1], [], [2, 2]]), 0, 1)[0] == 1
    assert forever(incoming([[0, 1], [1, 1]]), 0, 2) is None
    latch = incoming([[0, 1], [1, 1]])
    for cap in (1, 2, 3, 4):
        x = (1, 0)
        for tick in range(1, 33):
            x = advance(latch, x, cap)
            expected = 2**tick - 1 if cap == 1 else tick if cap == 2 else 1
            assert x == (1, expected)
    print(f"{cases} two-stop board/start/limit cases passed; transient and unreachable cases passed. failures: 0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--board", type=json.loads)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int, default=1)
    parser.add_argument("--ticks", type=int, default=10)
    args = parser.parse_args()
    if args.board is None:
        check()
    else:
        if args.ticks < 0:
            parser.error("ticks must be nonnegative")
        pred = incoming(args.board)
        result = forever(pred, args.start, args.limit)
        x = start_counts(pred, args.start)
        for _ in range(args.ticks):
            x = advance(pred, x, args.limit)
        print(f"At tick {args.ticks}: {x}; settings needed at this tick: {max(x)}")
        print("No finite drawer lasts forever." if result is None else
              f"Least all-time drawer: {result[0]} settings; certificate weights: {result[1]}")
