"""Check the early lift argument independently on the seven-node tree."""
import pytest

CHILDREN = [{2*i+1, 2*i+2} if i < 3 else set() for i in range(7)]


def replay(moves):
    board, placed, levels = set(), [], []
    for v in moves:
        if not CHILDREN[v] <= board:
            raise ValueError(f"Missing children at {v}")
        if v not in board:
            placed.append(v)
        board.symmetric_difference_update({v})
        levels.append(len(board))
    return placed, board, levels


def all_finishes(held, used, moves):
    if 0 in held:
        yield moves
    for v, children in enumerate(CHILDREN):
        if v in used and (v not in held or v == 0):
            continue
        if not children <= held:
            continue
        # An unplaced parent still needs this child.
        if v in held and (v-1)//2 not in used:
            continue
        yield from all_finishes(held ^ {v}, used | {v}, moves + [v])


def pull(places, finish):
    after = {v: [] for v in finish}
    for v in set(places) - finish:
        a = (v-1)//2
        while a not in finish:
            a = (a-1)//2
        after[a].append(v)
    return [w for v in places for w in [v] + sorted(after.get(v, []))]


def test_every_seven_node_finish():
    moved = shorter = 0
    for moves in all_finishes(set(), set(), []):
        places, finish, levels = replay(moves)
        assert len(places) == len(set(places)) == 7
        early = pull(places, finish)
        p, f, new_levels = replay(early)
        assert (p, f) == (places, finish)
        assert len(early) == len(moves)
        assert all(a <= b for a, b in zip(new_levels, levels, strict=True))
        for v in set(places) - f:
            parent = (v-1)//2
            last_parent = max(i for i, x in enumerate(early) if x == parent)
            lift = max(i for i, x in enumerate(early) if x == v)
            assert last_parent < lift
            assert all(x in early[:last_parent+1] for x in early[last_parent+1:lift])
        moved += early != moves
        shorter += max(new_levels) < max(levels)
    assert moved > 0 and shorter > 0


def test_placing_a_child_twice_invalidates_the_exchange():
    # After 0 the child 3 is missing. The replacement must precede the lift.
    prefix = [3, 4, 1, 3, 5, 6, 2, 0]
    assert replay(prefix + [3, 1])[1] == {0, 2, 3, 4, 5, 6}
    with pytest.raises(ValueError, match="Missing children at 1"):
        replay(prefix + [1, 3])


def check_handoffs(moves, finish):
    """Examine every cut just before a placement and after its lifts."""
    held, seen = set(), set()
    pending = set()
    for i, v in enumerate(moves):
        if v in held:
            held.remove(v)
            continue
        seen.add(v)
        sites = {v}
        for _ in range(2):
            sites.update(set().union(*(CHILDREN[u] for u in sites)))
        assert sites <= seen
        expected = (finish & sites) if v in finish else ((held & sites) | {v})
        held.add(v)
        after = held.copy()
        for u in moves[i+1:]:
            if u not in after:
                break
            after.remove(u)
        assert after & sites == expected
        pending.add(len((after & sites) - finish))
    return pending


def test_normalized_handoffs_and_deferred_lift_boundary():
    counts = set()
    normalized = set()
    total = 0
    # pull is a function of just these two arguments. Retain every
    # input play, then check each distinct argument pair once.
    for moves in all_finishes(set(), set(), []):
        places, finish, _ = replay(moves)
        total += 1
        normalized.add((tuple(places), frozenset(finish)))
    assert (total, len(normalized)) == (86816, 5120)
    for places, finish in normalized:
        counts.update(check_handoffs(pull(places, finish), finish))
    # Both cases occur, including a whole branch awaiting a lift.
    assert counts == {0, 1, 2, 3}

    # Legal but delayed. The parent at 1 stays, yet its child 3
    # remains through the next placement. Normalization is essential.
    late = [3, 4, 1, 5, 6, 2, 0, 3]
    places, finish, _ = replay(late)
    with pytest.raises(AssertionError):
        check_handoffs(late, finish)
    check_handoffs(pull(places, finish), finish)


def test_release_on_a_changed_board():
    # The left branch has 1, 3 and 4. Its final board will be empty.
    # We may also have used the right branch to place 0 in the meantime.
    places = [3, 4, 1, 5, 6, 2, 0]
    _, finish, _ = replay(places + [1, 3, 4])
    assert finish == {0, 2, 5, 6}
    left = {1, 3, 4}
    for mask in range(16):
        outside = {v for i, v in enumerate([0, 2, 5, 6]) if mask & (1 << i)}
        board = left | outside
        for v in sorted(left - finish):
            assert CHILDREN[v] <= board
            board.remove(v)
        assert board == outside

    # Violating agreement on the left branch, or lifting bottom-up,
    # destroys the support needed for lifting 1.
    with pytest.raises(ValueError, match="Missing children at 1"):
        replay(places + [4, 3, 1])
    with pytest.raises(ValueError, match="Missing children at 1"):
        replay(places + [3, 1])
