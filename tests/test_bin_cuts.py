"""Independent finite checks for the moving interval argument."""
from itertools import product

from research.frame import check_overlap


def choices(width, bands):
    return product(*(range(1+i*width, 1+(i+1)*width) for i in range(bands)))


def test_bad_cut_bound_including_empty_and_oversized_thresholds():
    # Exhaust every bad set, even ones which are not unions of short spans.
    for width, bands in [(2, 0), (1, 4), (2, 4), (3, 3), (4, 2)]:
        masks = [sum(1 << (i-1) for i in c) for c in choices(width, bands)]
        assert len(set(masks)) == len(masks) == width**bands
        for bad in range(1 << (width*bands)):
            hits = [(c & bad).bit_count() for c in masks]
            for r in range(bands+2):
                losses = sum(h >= r for h in hits)
                assert losses * width**r <= bad.bit_count()**r * len(masks)


def test_equality_may_leave_no_fixed_cut():
    # T=2, pD=1, r=1 and L=2. Moving the cut after seeing the bad edge
    # appears to work, but can make a penny jump on an unchanged board.
    forbidden = [{1}, {2}]
    assert all(any(b.isdisjoint(c) for c in choices(2, 1)) for b in forbidden)
    assert not any(all(b.isdisjoint(c) for b in forbidden) for c in choices(2, 1))
    assert bins({2}, (2,)) == {1}
    assert bins({2}, (1,)) == {2}


def bins(labels, cuts):
    return {1+sum(c < x for c in cuts) for x in labels}


def cover(labels, span):
    anchors = []
    for x in sorted(labels):
        if not anchors or x > anchors[-1] + span:
            anchors.append(x)
    return anchors


def test_project_every_three_edge_choice_on_the_clean_sixteen_witness():
    moves = (check_overlap.HERE / "overlap.md").read_text().split("```text")[1].split("```")[0].split()
    check_overlap.witness(moves, target="D")
    rows = {c: set() for c in "ABCDE"}
    frames = []
    for token in moves:
        rows[token[0]] ^= {int(token[1:])}
        labels = set.union(*rows.values())
        anchors = cover(labels, 2)
        bad = {edge for x in anchors for edge in (x, x+1)}
        frames.append((labels, anchors, bad))
    assert max(len(labels) for labels, _, _ in frames) == 6
    assert max(len(a) for _, a, _ in frames) < 6
    durations = set()
    for cuts in choices(3, 5):
        board = set()
        ticks = 0
        for labels, anchors, bad in frames:
            after = bins(labels, cuts)
            assert len(after) <= len(anchors) + len(bad.intersection(cuts))
            changed = after ^ board
            if changed:
                assert len(changed) == 1
                j, = changed
                assert j == 1 or j-1 in board
                ticks += 1
            board = after
        assert board == {6}
        durations.add(ticks)
    assert 6 <= min(durations) < max(durations) <= 67
