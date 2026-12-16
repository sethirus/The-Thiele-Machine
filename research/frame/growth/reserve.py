"""The two-ticket family and its least integer reserve. Run as a module."""
from ..button_room import Desk


def _piles(m):
    return [(m+1,), (0, m, m+1)] + [(i-2, i-1) for i in range(2, m+2)]


def family(m):
    if type(m) is not int or m < 2:
        raise ValueError("Use an integer m >= 2")
    shut = m+2
    piles = _piles(m)
    buttons = tuple(tuple(shut if x == i else i if x in sources else x
                          for x in range(shut+1)) for i, sources in enumerate(piles))
    return Desk(shut+1, frozenset(range(shut+1)), buttons, (2,)*shut)


def least(m):
    if type(m) is not int or m < 2:
        raise ValueError("Use an integer m >= 2")
    a = (2**(m+1) + (-1)**m)//3
    row = [a, a+2**m]
    for _ in range(m):
        row.append((row[-2]+row[-1])//2)
    return tuple(row + [row[1]])


class Wheel:
    """One fixed wiring at the minimum width. State is (place, setting).

    A ticket is emitted on each press. The next press uses only the state.
    Positions outside a place's reserve are unreachable from the blank.
    """

    def __init__(self, m):
        self.counts = least(m)
        self.shut = m + 2
        self.width = self.counts[self.shut]
        self.piles = _piles(m)

    def _check(self, button, x, j):
        if not (type(button) is int and 0 <= button < self.shut and
                type(x) is int and 0 <= x <= self.shut and
                type(j) is int and 0 <= j < self.width):
            raise ValueError("Invalid button or state")

    def press(self, button, state):
        """Return (new state, ticket), using only the arrivals on this button."""
        x, j = state
        self._check(button, x, j)
        if j >= self.counts[x]:
            return state, 0
        if x == button:
            return (self.shut, j), 1
        offset = 0
        for source in self.piles[button]:
            if x == source:
                index, ticket = divmod(offset + j, 2)
                return (button, index), ticket
            offset += self.counts[source]
        return state, 0

    def undo(self, button, state, ticket):
        """Return the unique input or None for an unused output socket."""
        y, j = state
        self._check(button, y, j)
        if type(ticket) is not int or ticket not in (0, 1):
            raise ValueError("Invalid ticket")
        if j >= self.counts[y]:
            return state if ticket == 0 else None
        if y == self.shut:
            if ticket == 0:
                return state
            return (button, j) if j < self.counts[button] else None
        sources = self.piles[button]
        if y != button:
            return state if ticket == 0 and y not in sources else None
        rank = 2*j + ticket
        for source in sources:
            if rank < self.counts[source]:
                return source, rank
            rank -= self.counts[source]
        raise ArithmeticError("Unfilled arrival on a tight row")


if __name__ == "__main__":
    for m in (2, 3, 4, 8, 20):
        desk, row = family(m), least(m)
        if desk.step(row) != row or max(row) > 3 * min(row):
            raise ArithmeticError("The proposed reserve failed")
        print(f"{desk.n} places, {max(row):,} settings. Fractional fit within 3.")
