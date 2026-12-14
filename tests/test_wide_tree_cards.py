"""Exercise the generation steps separately from the long kernel replays."""
from pathlib import Path

from research.uncomputation.tree_clock_tools.checked import (
    check_eleven, check_twelve, make_bounds, photographs, twelve_slots,
)


def test_factor_and_reassemble_offers(tmp_path):
    # No leaf of the four-level split may be empty. Use uneven lengths,
    # repeated entries and several distance layers to check the numbering.
    rows = {i: [((i, i), 7), ((i+1, i), 3)] for i in range(1, 51)}
    photographs.generate_slips(tmp_path, 12, rows)
    twelve_slots.split_offers(tmp_path)
    text = (tmp_path / "Split12.v").read_text().split("routes : sheet := ")[1]
    for j in range(16, 0, -1):
        body = (tmp_path / f"Offers{j-1}.v").read_text().split(" : sheet := ")[1][:-2]
        text = text.replace(f"part{j}", body)
    assert text == (tmp_path / "Slips12.v").read_text().split("routes : sheet := ")[1]


def test_extra_columns_only_refine_and_keep_every_arrow():
    g = make_bounds.leaf_cards()
    for _ in range(2):
        g, _, _ = make_bounds.combine(g, 12, 9)
    for height, columns in [(4, 9), (5, 6)]:
        before, old, _ = make_bounds.combine(g, 12, columns)
        after, new = twelve_slots.extra_columns(g, height)
        assert old.keys() == new.keys()
        previous = {}
        for point, card in new.items():
            assert previous.setdefault(card, old[point]) == old[point]
        # Project every new edge to the original grid.
        edges = {i: set() for i in before}
        for card, (size, top, destinations) in after.items():
            i = previous[card]
            assert before[i][:2] == (size, top)
            edges[i].update(previous[d] for d in destinations)
        assert all(edges[i] == set(row[2]) for i, row in before.items())


def test_four_highs_then_discount():
    assert twelve_slots.update_four((12, 11, 10, 9, 8, 7), 5) == (12, 11, 10, 9, 5)
    assert twelve_slots.update_four((12, 11, 10), 4) == (12, 11, 10, 4)
    assert twelve_slots.update_four((12, 11, 10), 0) == ()


def test_original_witness_matches_load_split():
    for module, stock, total, pair, charges in (
        (check_eleven, 11, 783, (3, 7), (352, 430)),
        (check_twelve, 12, 723, (3, 8), (304, 418)),
    ):
        name = "Eleven" if stock == 11 else "Twelve"
        source = (Path(module.__file__).parent / (name + ".v")).read_text()
        raw = source.split(f"Definition clean6_{stock} : list nat := [")[1].split("]")[0]
        moves = [int(x) for x in raw.split(";")]
        assert len(moves) == total and moves.count(0) == 1
        # Descend from the leading 1 of the binary heap address to
        # determine which of the two branches a move belongs to.
        def branch(j):
            return (j + 1) >> ((j + 1).bit_length() - 2)

        assert tuple(sum(branch(i) == side for i in moves if i)
                     for side in (2, 3)) == charges
        assert sum(charges) + 1 == total
        down = set()
        for i in moves:
            if i == 0:
                sizes = [sum(branch(j) == side for j in down)
                         for side in (2, 3)]
                assert tuple(sorted(sizes)) == pair
            assert i < 127 and (i >= 63 or {2*i+1, 2*i+2} <= down)
            down.symmetric_difference_update({i})
            assert len(down) <= stock
        assert down == {0}
