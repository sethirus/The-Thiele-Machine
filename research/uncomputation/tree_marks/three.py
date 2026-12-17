"""Attaining the wide-stock clock on numbered trees. Heap indices start at 1."""
from .greedy import play as full

# Short visits from Fast.v, shifted from zero-based indexing. Omit the
# root placement so that the same prefix can be used on the way back.
SMALL = {
    2: [4, 5, 2, 4, 5, 6, 7, 3],
    3: [12, 13, 6, 12, 13, 14, 15, 7, 3, 7, 14, 15, 8, 9, 4, 8,
        9, 10, 11, 5, 10, 11, 2],
    4: [24, 25, 12, 26, 27, 13, 6, 12, 24, 25, 13, 26, 27, 16, 17, 8,
        18, 19, 9, 4, 8, 16, 17, 9, 18, 19, 20, 21, 10, 20, 21, 22,
        23, 11, 5, 2, 5, 11, 22, 23, 28, 29, 14, 28, 29, 30, 31, 15,
        30, 31, 7, 3, 7],
}


def _under(root, moves):
    for node in moves:
        lead = 1 << (node.bit_length()-1)
        yield (root-1)*lead + node


def _visit(h, end):
    if h in SMALL:
        seq = SMALL[h] + [1]
    else:
        seq = []
        limit = 1 << (h-2)
        for branch in range(8, 16):
            lower = list(_under(branch, range(limit-1, 1, -1)))
            seq.extend(lower)
            seq.append(branch)
            seq.extend(reversed(lower))
        seq.extend(range(7, 0, -1))
    # Each site is placed exactly once. Keeping a last lift's penny
    # grows the new suffix monotonically, so its peak is at the end.
    n = (2 << h)-1
    keep = min(n, end) - (2*n-len(seq))
    if keep < 0:
        raise ValueError("more places needed for this visit")
    seen, positions = set(), []
    for i, node in enumerate(seq):
        if node in seen:
            positions.append(i)
        seen.add(node)
    omitted = set(positions[len(positions)-keep:])
    return [node for i, node in enumerate(seq) if i not in omitted]


def _clean(h, s):
    visit = _visit(h, s)
    return visit + visit[-2::-1]


def schedule(h, s, budget):
    """A clean play, or a ValueError outside the proved range."""
    if h >= 5 and s == 1 << (h-1) and budget >= 0:
        if budget < 3:
            return _ordinary(h, s, budget)
        # The left child now costs one repeat on its one-mark schedule.
        left = _ordinary(h-1, s, 1) if budget < 5 else full(h-1, s)
        moves = list(_under(2, left))
        moves.extend(_under(6, full(h-2, s-1)))
        if budget == 3:
            visit = list(_under(7, _visit(h-2, s-4)))
            return moves + visit + [3, 1, 2, 3] + visit[::-1] + [6]
        moves.extend(_under(14, full(h-3, s-2)))
        last = list(_under(15, range(s//2-1, 0, -1)))
        return moves + last + [7, 3, 1, 2, 3, 6, 7, 14] + last[::-1]
    if h < 4 or s < (1 << (h-1))+1 or budget < 0:
        raise ValueError("outside the wide-stock theorem")
    return _ordinary(h, s, budget)


def _ordinary(h, s, budget):
    if budget == 0:
        return _clean(h, s)
    left = _clean(h-1, s) if budget <= 2 else full(h-1, s, require_split=True)
    moves = list(_under(2, left))
    if budget == 1:
        visit = list(_under(3, _visit(h-1, s-2)))
        return moves + visit + [1, 2] + visit[::-1]
    moves.extend(_under(6, full(h-2, s-1)))
    if budget >= 4:
        moves.extend(_under(7, full(h-2, s-2)))
        return moves + [3, 1, 2, 3, 6, 7]
    visit = list(_under(7, _visit(h-2, s-4)))
    return moves + visit + [3, 1, 2, 3] + visit[::-1] + [6]
