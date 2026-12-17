"""Validate all schedule references before the large grid replay."""


def test_ordered_address_schedules_require_every_certificate():
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_addresses
    names = [f"D{index}" for index in range(66)]
    code = check_addresses.proofs(names)
    assert code.count("Lemma location") == len(names)
    assert code.count("exact (conj ") == len(names)
    for name in names:
        assert f"correct {name}.task=true." in code
        assert f"conj {name}.enough location{name})" in code
    for wrong in (names[:-1], names[1:] + names[1:2], names + names[:1]):
        with pytest.raises(ValueError, match="66 distinct"):
            check_addresses.proofs(wrong)


def test_price_columns_use_card_load_and_free_changes(tmp_path):
    import pytest
    from research.uncomputation.tree_clock_tools.checked import price_rows as prices

    graph = {1: (0, False, [2]), 2: (1, False, [1, 3]), 3: (2, True, [2])}
    # The free change requires load at most one. The last card can
    # only appear while two places are available.
    assert prices.tables(graph, 3, [2, 1]) == [
        {1: 0, 2: 1, 3: 1000}, {1: 0, 2: 1, 3: 2}]
    assert prices.compare(graph, 3, ["base 12 1 7 3 2", "base 12 0 7 3 1000"]) == (1, 2)
    for row in ("base 12 0 7 3 2", "base 12 -1 7 3 2", "base 12 1 7 3 3"):
        with pytest.raises(ValueError):
            prices.compare(graph, 3, [row])
    with pytest.raises(ValueError):
        prices.tables(graph, 3, [1, 2])
    broken = tmp_path / "cards"
    broken.write_bytes(b"")
    with pytest.raises(ValueError, match="Wrong export"):
        prices.replay(11, broken, broken)


def test_price_proof_is_bound_to_the_requested_schedule(tmp_path):
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_addresses, price_rows
    graph = {1: (0, False, [2]), 2: (1, True, [1])}
    code = price_rows.render(graph, "D999")
    assert "Definition plan := Bundle.tests D999.task." in code
    assert "checks g5 3%positive tariff 11 plan=true" in code
    assert "(obligations D999.task)=true" in code
    assert "Definition price1" not in code
    assert "Definition target := (197,fst (fst D999.task))." in code
    assert "Locations11.locationD999" in code
    assert "named5 endpoints graph_bound" in code
    assert "Print Assumptions certificate." in code
    with pytest.raises(ValueError, match="positive price"):
        price_rows.render(graph, "D1")
    with pytest.raises(ValueError, match="eleven"):
        check_addresses.replay(tmp_path, None, ["D999"])
    with pytest.raises(ValueError, match="Repeated"):
        check_addresses.replay(tmp_path, tmp_path / "rows", ["D999", "D999"])


def test_finishes_match_numbered_boards_and_reject_bad_grids():
    from io import BytesIO
    from struct import pack
    import pytest
    from research.uncomputation.tree_clock_tools.checked.finish_rows import finishes

    def level(rows):
        return pack("=I", len(rows)) + b"".join(pack("=IIII", *r) for r in rows)

    # Give every ordered pair its own row, sharing only under child exchange.
    def grid(size):
        return level([(b, i, j, 1 + b * size**2 + (min(i, j)-1)*size + max(i, j)-1)
                      for b in (0, 1) for i in range(1, size+1) for j in range(1, size+1)])

    def numbered(mask, i=0):
        b = (mask >> i) & 1
        if i >= 3:
            return (b,)
        return b, *sorted((numbered(mask, 2*i+1), numbered(mask, 2*i+2)))

    groups = finishes(BytesIO(grid(2) + grid(8)), 2, 7)
    for count, group in enumerate(groups):
        labelled = {numbered(mask) for mask in range(1, 128, 2) if mask.bit_count() == count}
        assert {t for t, _ in group} == labelled
        assert len(group) == len(labelled)
        assert all(i > 0 for _, i in group)
    with pytest.raises(ValueError, match="Conflicting"):
        finishes(BytesIO(level([(1, 1, 2, 4), (1, 2, 1, 5)])), 1, 3)
    with pytest.raises(ValueError, match="Truncated"):
        finishes(BytesIO(grid(2)[:-1]), 1, 3)


def test_finish_needs_the_right_board_even_at_one_address():
    import pytest
    from research.uncomputation.tree_clock_tools.checked.finish_rows import endpoint

    # A correction on just one board cannot raise another board at the same address.
    group = [("left", 2), ("right", 2)]
    assert endpoint(group, {2: 8}, {"left": 10, "right": 11}, 10) == 2
    for changes in ({}, {"left": 10}, {"left": 11, "right": 12}):
        with pytest.raises(ValueError, match="Wrong endpoint"):
            endpoint(group, {2: 8}, changes, 10)
    for missing in ([], [("left", 0)]):
        with pytest.raises(ValueError, match="Missing finish"):
            endpoint(missing, {2: 10}, {}, 10)
