"""Return witness plays for the four clocks in the forest recurrence.

Number from 1 at the root, with children 2v and 2v+1. A negative
number lifts a penny. The mark budget excludes the one recording toll.
Use breadth-first distances from/to empty instead of filling unused
entries of the all-pairs table. No root moves occur in either search.
"""
from collections import deque


def _distances(children, room, budget, reverse):
    empty = (0, 0)
    paths = {empty: (0, None, None)}
    pending = deque([empty])
    while pending:
        node = pending.popleft()
        board, spent = node
        length = paths[node][0]
        for v, need in children.items():
            place = 1 << v
            down = bool(board & place)
            if not down and board.bit_count() >= room:
                continue
            marked = board & need != need
            # In reverse, an unsupported placement undoes a paid lift.
            if marked and (down == reverse or spent == budget):
                continue
            nxt = board ^ place, spent + marked
            if nxt not in paths:
                paths[nxt] = length+1, node, -v if down != reverse else v
                pending.append(nxt)
    return paths


def _recover(paths, node):
    steps = []
    while node != (0, 0):
        _, node, step = paths[node]
        steps.append(step)
    return steps


def clocks(height, stock, budget):
    """An attaining list per job, or None for infeasible jobs."""
    if min(height, stock, budget) < 0:
        raise ValueError("height, stock and marks must be nonnegative")
    jobs = dict.fromkeys(("visit", "clean", "move", "copy"))
    if not stock:
        return jobs
    last = (1 << (height + 1)) - 1
    children = {v: (3 << (2*v) if 2*v <= last else 0) for v in range(2, last+1)}
    root_needs = (3 << 2) if height else 0
    out = _distances(children, stock, budget, False)
    options = [node for node in out if node[0].bit_count() < stock
               and node[0] & root_needs == root_needs]
    if not options:
        return jobs
    best = min(options, key=lambda node: out[node][0])
    jobs["visit"] = _recover(out, best)[::-1] + [1]
    for name, capacity, middle in (("clean", stock-1, [1]), ("move", stock, [1, "move"])):
        back = _distances(children, capacity, budget, True)
        # Group returns by exact finish board before splitting the allowance.
        by_board = {}
        for node in back:
            by_board.setdefault(node[0], []).append(node)
        match = min(((out[n][0]+back[k][0], n, k) for n in options
                     for k in by_board.get(n[0], ()) if n[1]+k[1] <= budget), default=None)
        if match is None:
            continue
        _, start, end = match
        prefix, suffix = _recover(out, start)[::-1], _recover(back, end)
        jobs[name] = prefix + middle + suffix
        if name == "move":
            jobs["copy"] = prefix + [1, "copy", -1] + suffix
    return jobs
