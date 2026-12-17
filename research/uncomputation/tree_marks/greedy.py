"""Minimum marks for a complete tree at 2N-1 moves. See Greedy.v.

The only data carried down the recursion are height, available places,
and the size allowed for the top group at the turn (measured in leaves).
"""
from functools import cache


@cache
def _cost(h, s, leaves):
    if 1 << h <= leaves:
        return 0
    if leaves < 2:
        raise ValueError("a fork needs two leaves")
    return 1 + price(h - 1, s) + _offer(h - 1, s - 1, leaves - 1)


def _offer(h, s, leaves):
    paid = 1 + price(h, s)
    if leaves == 1:
        return paid
    return min(paid, _cost(h, s, leaves))


def price(height, stock):
    """Number of marks. Impossible stock is signalled separately."""
    if height < 0 or stock < (height + 2 if height else 1):
        raise ValueError("invalid height or stock below the visit minimum")
    return _cost(height, stock, (stock + 1) // 2)


def play(height, stock, *, require_split=False):
    """Heap toggles from 1 at the root. A forced split charges even on a roomy tree."""
    price(height, stock)
    if require_split and height < 2:
        raise ValueError("a lift at a leaf cannot cost a mark")
    moves = []

    def fill(h, v):
        if h:
            fill(h - 1, 2*v)
            fill(h - 1, 2*v + 1)
        moves.append(v)

    def clean(h, v, s, leaves, force=False):
        # Return the list of pending lifts below v, with parents first.
        if not force and 1 << h <= leaves:
            start = len(moves)
            fill(h, v)
            return moves[start:-1][::-1]
        moves.extend(clean(h - 1, 2*v, s, (s + 1) // 2))
        paid = leaves == 2 or 1 + price(h-1, s-1) < _cost(h-1, s-1, leaves-1)
        pending = clean(h-1, 2*v+1, s-1, s//2 if paid else leaves-1)
        if paid:
            moves.extend(pending)
            pending = []
        moves.append(v)
        return [2*v, 2*v+1, *pending]

    moves.extend(clean(height, 1, stock, (stock+1)//2, require_split))
    return moves
