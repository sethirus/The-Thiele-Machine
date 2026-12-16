"""Exact outside settings for a finite button machine. Chapter 21, claim 92d."""
from __future__ import annotations
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Desk:
    n: int
    starts: frozenset[int]
    buttons: tuple[tuple[int, ...], ...]
    tickets: tuple[int, ...]

    def __post_init__(self):
        def index(x):
            return type(x) is int and 0 <= x < self.n

        if type(self.n) is not int or not self.starts or not all(map(index, self.starts)):
            raise ValueError("Choose a nonempty subset of the inside states")
        if any(len(f) != self.n or not all(map(index, f)) for f in self.buttons):
            raise ValueError("Every button must map all inside states to inside states")
        if len(self.tickets) != len(self.buttons) or any(
            type(k) is not int or k < 1 for k in self.tickets
        ):
            raise ValueError("Give each button a positive integer ticket count")

    @property
    def initial(self):
        return tuple(int(x in self.starts) for x in range(self.n))

    def step(self, row):
        result = list(row)
        for f, k in zip(self.buttons, self.tickets):
            incoming = [0] * self.n
            for x, y in enumerate(f):
                incoming[y] += row[x]
            for y, total in enumerate(incoming):
                result[y] = max(result[y], (total + k - 1) // k)
        return tuple(result)

    def rows(self, presses):
        if type(presses) is not int or presses < 0:
            raise ValueError("Expected a nonnegative number of presses")
        row = self.initial
        yield row
        for _ in range(presses):
            row = self.step(row)
            yield row

    def minimum(self, presses):
        """Count only. Never allocate the wheel."""
        for row in self.rows(presses):
            pass
        return max(row)

    def lifetime(self, width):
        """Largest supported deadline, or None for indefinite service."""
        if type(width) is not int or width < 1:
            raise ValueError("Expected a positive wheel size")
        row, t = self.initial, 0
        while True:
            new = self.step(row)
            if new == row:
                return None
            if max(new) > width:
                return t
            row, t = new, t + 1

    def wire(self, presses):
        """Materialize the minimum desk. Cost grows with the number of settings.

        For each button return a dictionary (state, setting) -> (state, setting,
        ticket). Tickets are numbered from zero. Only the first two values persist.
        """
        sheets = self.rows(presses)
        row = next(sheets)
        previous = (0,) * self.n
        wires = [{} for _ in self.buttons]
        used = [[0] * self.n for _ in self.buttons]
        for new in sheets:
            for a, (f, k) in enumerate(zip(self.buttons, self.tickets)):
                for x, y in enumerate(f):
                    for slot in range(previous[x], row[x]):
                        wheel, ticket = divmod(used[a][y], k)
                        wires[a][x, slot] = (y, wheel, ticket)
                        used[a][y] += 1
            previous, row = row, new

        width = max(row)
        for a, k in enumerate(self.tickets):
            free = ((y, *divmod(j, k)) for y in range(self.n)
                    for j in range(used[a][y], width * k))
            for pair in product(range(self.n), range(width)):
                if pair not in wires[a]:
                    wires[a][pair] = next(free)
        return width, wires


def example(second, k):
    # Positions in order U, V, A, B.
    buttons = (((2, 3, 2, 2), (3, 2, 3, 3)) if second else
               ((2, 2, 2, 3), (3, 3, 2, 3)))
    return Desk(4, frozenset(range(4)), buttons, (k, k))


if __name__ == "__main__":
    for k in (1, 2, 3):
        for second in (False, True):
            machine = example(second, k)
            t = machine.lifetime(21)
            print(f"Desk {1+second}, {k} ticket choices. Settings for ten presses "
                  f"{machine.minimum(10):,}. Presses with 21 settings "
                  f"{'unlimited' if t is None else t}.")
