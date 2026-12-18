"""Feed the strip game's move table to the room rule of row 92d.

The question is whether that rule, which takes any finite desk and
returns the outside room it needs, returns the strip's wall.  The
answer fixed before the run: it does if some number the rule returns
depends on the slots S and the marks M the way the wall does.

The table below is the one in RootStrip.v: Place and Unplace toggle a
penny whose left neighbour is held, and a paid lift removes a penny
whose left neighbour is absent.
"""

from collections import deque
from itertools import combinations

FREE, PAID = "flip", "wipe"


def wall(slots, marks):
    return 2**slots - 1 + marks * 2 ** (slots - 2)


def boards(slots, squares):
    return [
        frozenset(c)
        for size in range(slots + 1)
        for c in combinations(range(1, squares + 1), size)
    ]


def held(k, board):
    return k == 1 or (k - 1) in board


def flip(k, board, slots):
    if k not in board and held(k, board) and len(board) < slots:
        return board | {k}
    if k in board and held(k, board):
        return board - {k}
    return board


def wipe(k, board):
    if k in board and k >= 2 and (k - 1) not in board:
        return board - {k}
    return board


def table(slots, squares):
    every = boards(slots, squares)
    buttons = {}
    for k in range(1, squares + 1):
        buttons[(FREE, k)] = {b: flip(k, b, slots) for b in every}
    for k in range(2, squares + 1):
        buttons[(PAID, k)] = {b: wipe(k, b) for b in every}
    return every, buttons


def marks_needed(slots, squares):
    """Least number of paid lifts before each square is first covered."""
    _, buttons = table(slots, squares)
    start = frozenset()
    cost = {start: 0}
    queue = deque([start])
    while queue:
        board = queue.popleft()
        for (kind, _), move in buttons.items():
            after = move[board]
            price = cost[board] + (kind == PAID)
            if after not in cost or price < cost[after]:
                cost[after] = price
                if kind == PAID:
                    queue.append(after)
                else:
                    queue.appendleft(after)
    least = {}
    for board, price in cost.items():
        for square in board:
            least[square] = min(least.get(square, price), price)
    return least


def reach(slots, squares, marks):
    least = marks_needed(slots, squares)
    return max(square for square, price in least.items() if price <= marks)


def most_arrivals(slots, squares):
    """For each kind of button, the most boards it sends to one board."""
    _, buttons = table(slots, squares)
    worst = {FREE: 0, PAID: 0}
    for (kind, _), move in buttons.items():
        count = {}
        for after in move.values():
            count[after] = count.get(after, 0) + 1
        worst[kind] = max(worst[kind], max(count.values()))
    return worst


def room(slots, squares, presses, tickets, starts=None):
    """Row 92d: r' = max(r, most over buttons of ceil(arrivals / tickets))."""
    every, buttons = table(slots, squares)
    starts = [frozenset()] if starts is None else starts
    sheet = {b: 0 for b in every}
    for b in starts:
        sheet[b] = 1
    wheel = [max(sheet.values())]
    for _ in range(presses):
        after = dict(sheet)
        for (kind, _), move in buttons.items():
            arrivals = {}
            for b in every:
                if sheet[b]:
                    arrivals[move[b]] = arrivals.get(move[b], 0) + sheet[b]
            for b, total in arrivals.items():
                after[b] = max(after[b], -(-total // tickets[kind]))
        sheet = after
        wheel.append(max(sheet.values()))
    return wheel


def growth_class(slots, squares, paid=True):
    """The marked-walk rule of row 92j on the same table, one ticket a press.

    Returns the degree of the outside room, or None when a marked cycle
    forces it to keep doubling.
    """
    from .button_room import Desk
    from .growth.paths import classify

    every, buttons = table(slots, squares)
    place = {b: i for i, b in enumerate(every)}
    rows = tuple(
        tuple(place[move[b]] for b in every)
        for (kind, _), move in buttons.items()
        if paid or kind == FREE
    )
    desk = Desk(len(every), frozenset({place[frozenset()]}), rows, (1,) * len(rows))
    found = classify(desk)
    return found.degree, len(found.marks)


LOSSLESS = {FREE: 1, PAID: 1}
ONE_BIT = {FREE: 1, PAID: 2}
NO_LOSS_12 = [1, 1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 29, 45]


def measure(slots, most_marks, presses=12):
    squares = wall(slots, most_marks) + 1
    return {
        "reach": [reach(slots, squares, m) for m in range(most_marks + 1)],
        "wall": [wall(slots, m) for m in range(most_marks + 1)],
        "arrivals": most_arrivals(slots, squares),
        "no loss": room(slots, squares, presses, LOSSLESS),
        "one bit": room(slots, squares, presses, ONE_BIT),
        "one bit, every start": room(
            slots, squares, presses, ONE_BIT, boards(slots, squares)
        ),
    }


def verdict(cases):
    """True when the rule's output moves with the slots as the wall does."""
    walls = {tuple(case["wall"]) for case in cases.values()}
    rooms = {
        (tuple(case["no loss"]), tuple(case["one bit"])) for case in cases.values()
    }
    return len(walls) > 1 and len(rooms) == len(walls)


def main():
    cases = {2: measure(2, 3), 3: measure(3, 3), 4: measure(4, 2)}
    for slots, case in cases.items():
        assert case["reach"] == case["wall"], (slots, case)
        assert case["arrivals"] == {FREE: 1, PAID: 2}, (slots, case)
        print(f"{slots} slots: wall {case['wall']}, searched reach {case['reach']}")
        print(f"  room with no loss allowed: {case['no loss']}")
        print(f"  room with one bit per paid lift: {case['one bit']}")
    returned = verdict(cases)
    print("The room rule returns the wall." if returned else KEY)
    return 0 if not returned else 1


KEY = (
    "The room rule does not return the wall: its output is the same for "
    "2, 3 and 4 slots, and with one bit per paid lift it is 1."
)

if __name__ == "__main__":
    raise SystemExit(main())
