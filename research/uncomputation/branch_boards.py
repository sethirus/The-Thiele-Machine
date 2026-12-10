"""Shortest paths on small dependency graphs under the singleton-control rules."""

from collections import deque
from functools import lru_cache


def binary_tree(height):
    """Topological numbering starts with the leaves. Height counts edges."""
    width = 2**height
    graph = [()] * width
    start = 0
    while width > 1:
        graph.extend((i, i + 1) for i in range(start, start + width, 2))
        start += width
        width //= 2
    return graph


def search(graph, slots, budget, mixing):
    """One tick per guarded toggle or whole-register wipe. Slots are interchangeable.

    Allow one two-label word and any number of singletons, including duplicate
    labels in the mixture model. Keep a parent only on the first BFS visit.
    """
    needs = [sum(1 << i for i in parents) for parents in graph]
    target = 1 << (len(graph) - 1)
    start = ((0,) * slots, 0)
    queue = deque([(start, 0)])
    parent = {start: None}
    reach = None

    @lru_cache(None)
    def enabled(singles):
        return [1 << n for n, mask in enumerate(needs) if mask & singles == mask]

    while queue:
        state, ticks = queue.popleft()
        rows, used = state
        if target in rows:
            if reach is None:
                reach = ticks
            if rows.count(0) == slots - 1:
                path = []
                while parent[state] is not None:
                    state, move = parent[state]
                    path.append(move)
                return reach, path[::-1]
        singles = 0
        for value in rows:
            if value.bit_count() == 1:
                singles |= value
        paired = any(value.bit_count() == 2 for value in rows)
        for index, word in enumerate(rows):
            if index and rows[index - 1] == word:
                continue
            others = singles
            if word.bit_count() == 1 and rows.count(word) == 1:
                others ^= word
            moves = []
            for bit in enabled(others):
                after = word ^ bit
                if not mixing and (after.bit_count() > 1 or after & others):
                    continue
                if after.bit_count() > 2 or (after.bit_count() == 2 and paired):
                    continue
                moves.append((after, used, bit))
            if word and used < budget:
                moves.append((0, used + 1, 0))
            for after, spent, bit in moves:
                board = list(rows)
                board[index] = after
                new = (tuple(sorted(board)), spent)
                if new not in parent:
                    parent[new] = (state, (word, bit))
                    queue.append((new, ticks + 1))
    return reach, None



def replay(graph, slots, marks, mixing, path):
    """Replay canonical search moves on actual numbered registers."""
    rows = [0] * slots
    for before, bit in path:
        # The register named by its previous contents can have identical copies.
        slot = rows.index(before)
        if bit:
            node = bit.bit_length() - 1
            assert all(1 << p in rows[:slot] + rows[slot+1:] for p in graph[node])
            rows[slot] ^= bit
        else:
            assert before and marks > 0
            marks -= 1
            rows[slot] = 0
        assert all(w.bit_count() <= 1 + mixing for w in rows)
        assert sum(w.bit_count() == 2 for w in rows) <= int(mixing)
    assert sorted(rows) == [0] * (slots - 1) + [1 << (len(graph) - 1)]


def pyramid(height):
    width = height + 1
    graph = [()] * width
    start = 0
    while width > 1:
        graph.extend((i, i + 1) for i in range(start, start + width - 1))
        start += width
        width -= 1
    return graph


if __name__ == "__main__":
    cases = [
        ("tree2", binary_tree(2), [(4, 0), (4, 1), (5, 0), (5, 1)]),
        ("pyramid3", pyramid(3), [(5, 0), (5, 1)]),
        ("hybrid9", binary_tree(2) + [(6,), (7,)], [(4, 1)]),
        ("hybrid10", binary_tree(2) + [(6,), (7,), (8,)], [(4, 1)]),
        ("tree3", binary_tree(3), [(5, 0), (5, 1), (6, 0)]),
    ]
    for name, graph, budgets in cases:
        for slots, marks in budgets:
            for mixing in (False, True):
                reach, path = search(graph, slots, marks, mixing)
                if path is not None:
                    replay(graph, slots, marks, mixing, path)
                print(name, slots, marks, "mix" if mixing else "pennies",
                      reach, len(path) if path is not None else None, flush=True)
