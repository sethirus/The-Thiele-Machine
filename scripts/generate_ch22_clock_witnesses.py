"""Print Coq witnesses for the four- and five-register plain clocks.

A penny move toggles a whole answer in a register. The Coq checker replays
each proposed move under the mixing machine's own guard and counts ticks.
The enumeration here only supplies upper bounds for that machine.
"""
from collections import deque


def first_paths(registers):
    wall = 2**registers - 1
    frontier = deque([0])
    parent = {0: None}
    paths = {}
    while frontier and len(paths) < wall:
        board = frontier.popleft()
        enabled = ((board << 1) | 1) & ((1 << wall) - 1)
        if board.bit_count() == registers:
            enabled &= board
        while enabled:
            bit = enabled & -enabled
            enabled ^= bit
            target = board ^ bit
            if target in parent:
                continue
            parent[target] = board
            frontier.append(target)
            answer = bit.bit_length()
            if target & bit and answer not in paths:
                path = []
                state = target
                while state:
                    previous = parent[state]
                    path.append((state ^ previous).bit_length())
                    state = previous
                paths[answer] = list(reversed(path))
    assert len(paths) == wall
    return [paths[k] for k in range(1, wall + 1)]


if __name__ == "__main__":
    for registers in (4, 5):
        rows = ["[" + ";".join(map(str, path)) + "]" for path in first_paths(registers)]
        print(f"Definition witnesses{registers} : list (list nat) := [")
        print(";\n".join(rows) + "].")
