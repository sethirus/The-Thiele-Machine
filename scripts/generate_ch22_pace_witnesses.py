"""Generate fastest-pace tree plays by splitting the tree at its retained or paid heads."""
import argparse
from functools import cache
from math import inf


def nodes(height):
    return (2 << height) - 1


def group_patterns(room):
    @cache
    def patterns(level):
        # Each fringe contains the roots of complete subtrees needed by this group.
        if level == 0:
            return {(): ()}
        choices = list(patterns(level - 1).items())
        if level > 1:
            choices.append(((level - 1,), None))
        by_fringe = {}
        for i, (left, left_shape) in enumerate(choices):
            for right, right_shape in choices[i:]:
                fringe = tuple(sorted(left + right))
                group_size = nodes(level) - sum(map(nodes, fringe))
                if group_size + len(fringe) <= room:
                    by_fringe[fringe] = (left_shape, right_shape)
        return by_fringe

    return patterns


def schedule(height, room):
    patterns = group_patterns(room)

    def alternatives(forest, retained):
        for i, level in enumerate(forest):
            if i and forest[i - 1] == level:
                continue
            for fringe, shape in patterns(level).items():
                before = tuple(sorted(forest[:i] + forest[i + 1:] + fringe))
                group_size = nodes(level) - sum(map(nodes, fringe))
                first = max(0, retained - len(fringe))
                last = min(retained, room - len(before) - group_size)
                for old in range(first, last + 1):
                    drops = len(fringe) + old - retained
                    yield i, before, old, drops, shape

    @cache
    def cost(forest, retained):
        if not forest:
            return 0 if retained == 0 else inf
        return min((cost(before, old) + drops
                    for _, before, old, drops, _ in alternatives(forest, retained)), default=inf)

    def play(frontier, retained):
        if not frontier:
            return []
        forest = tuple(level for level, _ in frontier)
        for i, before, old, drops, shape in alternatives(forest, retained):
            if cost(before, old) + drops != cost(forest, retained):
                continue
            boundary, group = [], []

            def unpack(part, level, vertex):
                if part is None:
                    boundary.append((level, vertex))
                    return
                if level:
                    unpack(part[0], level - 1, 2 * vertex)
                    unpack(part[1], level - 1, 2 * vertex + 1)
                group.append(vertex)

            unpack(shape, *frontier[i])
            prefix = play(sorted(frontier[:i] + frontier[i + 1:] + boundary), old)
            return prefix + group + group[:-1][::-1] + [v for _, v in boundary[:drops]]
        raise ValueError("no minimizing predecessor")

    marks, retained = min((cost((height,), n), n) for n in range(room))
    if marks == inf:
        raise ValueError("no one-placement schedule in this room")
    trace = play([(height, 1)], retained)
    trace = trace[:trace.index(1) + 1]
    held, occupancy = set(), []
    for v in trace:
        held.symmetric_difference_update([v])
        occupancy.append(len(held))
    # Skip a lift after the last full board. This keeps that penny to the end.
    while len(held) < min(room, nodes(height)):
        last_full = max((i for i, size in enumerate(occupancy) if size == room), default=-1)
        lift = next(i for i in range(last_full + 1, len(trace)) if trace[i] in trace[:i])
        held.add(trace.pop(lift))
        occupancy[lift:] = [size + 1 for size in occupancy[lift + 1:]]

    held, placed = set(), set()
    paid = 0
    for v in trace:
        ready = v >= 1 << height or {2 * v, 2 * v + 1} <= held
        if v in held:
            paid += not ready
            held.remove(v)
        else:
            assert ready and v not in placed and len(held) < room
            placed.add(v)
            held.add(v)
    assert len(placed) == nodes(height) and 1 in held and paid == marks
    assert len(trace) == 2 * nodes(height) - min(room, nodes(height))
    return paid, trace


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("height", type=int)
    cli.add_argument("room", type=int)
    args = cli.parse_args()
    if args.height < 1 or not 1 <= args.room <= nodes(args.height):
        cli.error("use positive height and room no larger than the tree")
    marks, trace = schedule(args.height, args.room)
    print(f"Witness {args.room} {marks} {len(trace)}")
    print("[" + "; ".join(map(str, trace)) + "]")
