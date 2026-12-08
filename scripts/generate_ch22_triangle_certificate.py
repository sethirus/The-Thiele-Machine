"""Print the height-five weighted-clock certificate embedded in ch22_toll.v.

By default the output runs from TriangleClock.table through potential.
Use --six for the eight-penny invariant, or --tree-three for the zero-mark
tree clock at height three.
Coq verifies the tabulated inequalities on legal moves and the values at the
empty board and the goal independently of this generator.
"""

import argparse
from collections import deque
from collections.abc import Callable

HEIGHT = 5
ROOM = 7
MARK_PRICE = 4
LIMIT = 45


def requirements(height: int) -> list[int]:
    return [
        0 if depth == height else 3 << ((depth + 1) * (depth + 2) // 2 + column)
        for depth in range(height + 1)
        for column in range(depth + 1)
    ]


def zero_mark_component(height: int) -> Callable[[int], int]:
    """Membership in the empty board's component for the reversible game."""
    required = requirements(height)
    visited = bytearray(((1 << len(required)) + 7) // 8)
    visited[0] = 1
    queue = deque([0])
    while queue:
        board = queue.popleft()
        has_room = board.bit_count() < height + 2
        for index, parents in enumerate(required):
            penny = 1 << index
            if parents & ~board or (not has_room and not (board & penny)):
                continue
            other = board ^ penny
            byte, bit = divmod(other, 8)
            if not (visited[byte] & (1 << bit)):
                visited[byte] |= 1 << bit
                queue.append(other)
    return lambda board: (visited[board // 8] >> (board % 8)) & 1


def distances(predecessors: list[int], room: int, mark_price: int, limit: int) -> bytearray:
    """Capped cost to a board holding the root, using reverse legal moves."""
    distance = bytearray([limit]) * (1 << len(predecessors))
    buckets = [deque() for _ in range(limit)]
    for board in range(1, len(distance), 2):
        if board.bit_count() <= room:
            distance[board] = 0
            buckets[0].append(board)

    for cost, boards in enumerate(buckets):
        while boards:
            board = boards.popleft()
            if distance[board] != cost:
                continue
            for i, required in enumerate(predecessors):
                penny = 1 << i
                missing = required & ~board
                if board & penny:
                    if missing:  # The forward move placed this penny.
                        continue
                elif board.bit_count() == room:
                    continue
                previous = board ^ penny
                total = cost + 1 + (mark_price if missing else 0)
                if total < distance[previous]:
                    distance[previous] = total
                    buckets[total].append(previous)
    return distance


def write_certificate(
    *, node_count: int, room: int, leaf_count: int, value: Callable[[int], int], weighted: bool
) -> None:
    # Negative indices denote leaves. -1 is an unconstrained over-capacity board.
    branches = []
    index = {}

    def tree(level: int, board: int) -> int:
        if board.bit_count() > room:
            return -1
        if level == node_count:
            return -2 - value(board)
        low = tree(level + 1, board)
        high = tree(level + 1, board | (1 << level))
        if low == -1:
            return high
        if high == -1 or low == high:
            return low
        key = (level, low, high)
        if key not in index:
            index[key] = len(branches)
            branches.append(key)
        return index[key]

    root = tree(0, 0)
    labels = {-2 - cost: cost for cost in range(leaf_count)}
    name = "table" if weighted else "groups"
    print(f"Definition {name} : list (nat * list N) := [")
    for level in reversed(range(node_count)):
        pairs = []
        for node, (bit, low, high) in enumerate(branches):
            if bit == level:
                pairs.append(labels[low] + (labels[high] << 16))
                labels[node] = len(labels)
        words = []
        for start in range(0, len(pairs), 16):
            word = 1
            for pair in reversed(pairs[start:start + 16]):
                word = (word << 32) | pair
            words.append(f"{word:#x}%N")
        end = ";" if level else "]."
        print(f"  ({level}, [" + ";\n    ".join(words) + "])" + end)
    if weighted:
        print(f"Definition potential := lookup (fold_left group table leaves) {labels[root]}%N.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    game = parser.add_mutually_exclusive_group()
    game.add_argument("--six", action="store_true", help="print TriangleSix.groups")
    game.add_argument("--tree-three", action="store_true", help="print the height-three tree potential")
    args = parser.parse_args()
    if args.six:
        write_certificate(node_count=28, room=8, leaf_count=2, value=zero_mark_component(6), weighted=False)
    else:
        if args.tree_three:
            # Node v is stored in bit v-1. With cost clipped at 29 a
            # marked move cannot shorten a path below the zero-mark floor.
            required = [3 << (2*v-1) if v < 8 else 0 for v in range(1, 16)]
            room, mark_price, limit = 5, 29, 29
        else:
            required = requirements(HEIGHT)
            room, mark_price, limit = ROOM, MARK_PRICE, LIMIT
        values = distances(required, room, mark_price, limit)
        write_certificate(node_count=len(required), room=room, leaf_count=46, value=values.__getitem__, weighted=True)
