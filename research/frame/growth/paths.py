"""Claim 92j. Read the lossless degree from a Desk without choosing a deadline."""
from dataclasses import dataclass

from ..button_room import Desk


@dataclass(frozen=True)
class Growth:
    degree: int | None  # None iff a reachable marked cycle forces exponential growth
    # Each tuple gives the button, source, destination and returning second source.
    marks: tuple[tuple[int, int, int, int], ...]
    cycle: tuple[int, int, int, int] | None


def classify(desk: Desk) -> Growth:
    """Find all marks, retaining one witness per marked arrow."""
    if any(k != 1 for k in desk.tickets):
        raise ValueError("The marked walk rule requires one ticket per button")

    def reachable(starts):
        seen = set(starts)
        pending = list(seen)
        while pending:
            x = pending.pop()
            for f in desk.buttons:
                if f[x] not in seen:
                    seen.add(f[x])
                    pending.append(f[x])
        return seen

    live = sorted(reachable(desk.starts))
    down = {x: reachable([x]) for x in live}
    marks = {}
    cycle = None
    for a, f in enumerate(desk.buttons):
        for x in live:
            y = f[x]
            for z in live:
                if z != x and f[z] == y and z in down[y]:
                    marks[a, x] = (a, x, y, z)
                    if x in down[y]:
                        cycle = marks[a, x]
                    break
    witnesses = tuple(marks.values())
    if cycle is not None:
        return Growth(None, witnesses, cycle)

    # Every live place can be reached for free if we ignore marks. Without
    # a marked cycle we can erase repeated vertices without losing marks.
    grade = dict.fromkeys(live, 0)
    for _ in range(len(live) - 1):
        old = grade.copy()
        for a, f in enumerate(desk.buttons):
            for x in live:
                grade[f[x]] = max(grade[f[x]], old[x] + ((a, x) in marks))
        if grade == old:
            break
    return Growth(max(grade.values()), witnesses, None)


if __name__ == "__main__":
    for table in [((1, 1, 2), (0, 2, 2)), ((1, 1, 2), (0, 0, 2))]:
        desk = Desk(3, frozenset(range(3)), table, (1, 1))
        print(table, classify(desk))
        print("Least settings from zero through eight presses", [max(r) for r in desk.rows(8)])
