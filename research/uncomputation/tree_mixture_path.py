"""Shorten a window of a penny play, then replay the full mixed witness."""

import argparse
from pathlib import Path


def tree(height):
    parents = [0] * (2 ** (height + 1) - 1)

    def fill(h, node):
        if h:
            left, right = node + 1, node + 2**h
            parents[node] = 1 << left | 1 << right
            fill(h - 1, left)
            fill(h - 1, right)

    fill(height, 0)
    return parents


def replay(path, needs, slots):
    rows = [0] * slots
    for before, bit in path:
        slot = rows.index(before)
        singles = 0
        for i, word in enumerate(rows):
            if i != slot and word.bit_count() == 1:
                singles |= word
        support = needs[bit.bit_length() - 1]
        assert singles & support == support
        rows[slot] ^= bit
        assert max(w.bit_count() for w in rows) <= 2
        assert sum(w.bit_count() == 2 for w in rows) <= 1
    assert sorted(rows) == [0] * (slots - 1) + [1]


def shortcut(segment, initial, goal, needs, slots):
    """Search inside a window of a penny play. Untouched pennies stay put."""
    labels = sorted(set(segment))
    active = sum(1 << n for n in labels)
    fixed = initial & ~active
    room = slots - fixed.bit_count()
    def local(mask):
        return sum(1 << i for i, n in enumerate(labels) if mask & (1 << n))
    support = [local(needs[n]) for n in labels]
    enabled = [needs[n] & ~(active | fixed) == 0 for n in labels]
    def moves(state):
        board, pair = state
        singles = board ^ pair
        for n, mask in enumerate(support):
            if not enabled[n] or mask & singles != mask:
                continue
            bit = 1 << n
            if bit & board:
                yield board ^ bit, 0 if bit & pair else pair
            else:
                if board.bit_count() - bool(pair) < room:
                    yield board | bit, pair
                if not pair:
                    choices = singles & ~mask
                    while choices:
                        one = choices & -choices
                        choices ^= one
                        yield board | bit, bit | one
    ends = [(local(initial), 0), (local(goal), 0)]
    if ends[0] == ends[1]:
        return []
    fronts = [[e] for e in ends]
    parents = [{e: None} for e in ends]
    for _ in range(len(segment) - 2):
        side = int(len(fronts[1]) < len(fronts[0]))
        layer = []
        for state in fronts[side]:
            for dest in moves(state):
                if dest in parents[side]:
                    continue
                parents[side][dest] = state
                if dest in parents[1-side]:
                    path = []
                    cur = dest
                    while cur is not None:
                        path.append(cur)
                        cur = parents[0][cur]
                    path.reverse()
                    cur = parents[1][dest]
                    while cur is not None:
                        path.append(cur)
                        cur = parents[1][cur]
                    result = []
                    for (start, pair), (finish, new_pair) in zip(path, path[1:]):
                        bit = start ^ finish
                        if start & bit:
                            word = pair if bit & pair else bit
                        else:
                            word = new_pair ^ bit if new_pair & bit else 0
                        full_word = sum(1 << n for i, n in enumerate(labels) if word & (1 << i))
                        result.append((full_word, 1 << labels[bit.bit_length() - 1]))
                    return result
                layer.append(dest)
        fronts[side] = layer
        if not layer:
            break
    return None


def shorten(moves, height, slots):
    needs = tree(height)
    # The unmodified play must also replay without any mixed row.
    board = 0
    baseline = []
    for n in moves:
        bit = 1 << n
        baseline.append((board & bit, bit))
        board ^= bit
    replay(baseline, needs, slots)
    boards = [0]
    for n in moves:
        boards.append(boards[-1] ^ (1 << n))
    for length in (8, 12, 16, 22, 28, 36, 44, 54):
        for i in range(0, len(moves) - length + 1, 2):
            chunk = moves[i:i + length]
            if len(set(chunk)) > 15:
                continue
            local_path = shortcut(chunk, boards[i], boards[i + length], needs, slots)
            if local_path is not None:
                path = baseline[:i] + local_path + baseline[i + length:]
                replay(path, needs, slots)
                return path
    return None


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("height", type=int)
    p.add_argument("slots", type=int)
    p.add_argument("penny_path", type=Path)
    p.add_argument("--witness", type=Path, help="write before-mask and toggled-node columns")
    args = p.parse_args()
    moves = list(map(int, args.penny_path.read_text().split()))
    path = shorten(moves, args.height, args.slots)
    if args.witness and path is not None:
        args.witness.write_text("".join(f"{word} {bit.bit_length() - 1}\n" for word, bit in path))
    print("penny path", len(moves), "mixed witness", len(path) if path else None)
