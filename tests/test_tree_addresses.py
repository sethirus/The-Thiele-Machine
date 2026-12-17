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
    assert "Print Assumptions walk_bound." in code
    assert "fst (fst D999.task) = [9;9;9]" in code
    plain = price_rows.render(graph, "D7bbb", plain=True)
    assert "Definition task : Bundle.row := ([11;11;11;7],[],[])." in plain
    assert "Packed.fast task=true" in plain
    assert "Address11.correct task=true" in plain
    assert "D7bbb.enough D7bbb.located" in plain
    assert "Definition target := (172,fst (fst D7bbb.task))." in plain
    assert "BoardPrice.price" in plain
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


def test_twelve_prices_keep_actual_schedule_and_corrections(tmp_path):
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_addresses, price_rows

    graph = {1: (0, False, [2]), 2: (1, True, [1])}
    for name, cost, plan, row in [
        ("D69aaa", 177, "10;10;10;9;6", "nth 0 Cert12.cases"),
        ("D6aaaa", 175, "10;10;10;10;6", "nth 6 Cert12.cases"),
        ("D7aaaa", 173, "10;10;10;10;7", "([10;10;10;10;7],[],[])"),
    ]:
        code = price_rows.render_twelve(graph, name)
        assert f"Definition target := ({cost},[{plan}])." in code
        assert "Definition task : Bundle.row := " + row in code
        assert "fst (fst task) = snd target" in code
        assert "checks g5 3%positive tariff 12 plan=true" in code
        assert "Bundle.pass task=true" in code
        assert "Address12.correct task=true" in code
        assert "CardQuotes.covered g5 tariff (snd task)" in code
        assert "Endpoints.ends 5 g5 code5 tariff extra target=true" in code
        assert "BoardPrice.price" in code and "Print Assumptions walk_bound." in code

    with pytest.raises(ValueError, match="positive price"):
        check_addresses.replay(tmp_path, None, dozen=["D1"])
    with pytest.raises(ValueError, match="Repeated"):
        check_addresses.replay(tmp_path, None, dozen=["D7aaaa"]*2)
    with pytest.raises(ValueError, match="twelve"):
        check_addresses.replay(tmp_path, tmp_path / "rows", dozen=["D7aaaa"])


def test_quoted_tree_in_address_order():
    import re
    import pytest
    from research.uncomputation.tree_clock_tools.checked.price_rows import packed_column

    # Reconstruct all addresses from the generated Coq, independently
    # of the recursion used to generate the table. Include an uneven last level.
    data = {i: i % 13 if i % 3 else 1000 for i in range(1, 612)}
    names = {"End": None}
    for line in packed_column(data, 3).splitlines():
        lhs, rhs = line[:-1].split(" := ")
        name = lhs.split()[1]
        if name.startswith("b"):
            names[name] = int(re.search(r"(\d+)%N", rhs)[1])
            continue
        stack = []
        for token in reversed(rhs.replace("(", " ").replace(")", " ").split()):
            value = names[token]
            stack.append((value, stack.pop(), stack.pop()) if isinstance(value, int) else value)
        assert len(stack) == 1
        names[name] = stack[0]
    for key in range(1, 1224):
        i = key
        node = names["price3"]
        while i > 1 and node is not None:
            node = node[1 + i%2]
            i //= 2
        assert (None if node is None else node[0]) == data.get(key)
    with pytest.raises(ValueError, match="consecutive"):
        packed_column({1: 0, 3: 1}, 0)


def test_reduce_only_removes_proved_menu_rows():
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_addresses as checker
    from research.uncomputation.tree_clock_tools.checked import visit_tables

    for stock, count, selected, first_left in [
        (11, 84, ["Price999", "Price7bbb"], "(195,[10;9;9])"),
        (12, 72, ["Price12_7aaaa", "Price12_6aaaa", "Price12_69aaa"], "(175,[11;10;10;9;6])"),
    ]:
        prefix = "Price" if stock == 11 else "Price12_"
        menu = (visit_tables.HERE / f"visit{stock}.txt").read_text().splitlines()
        names = [prefix + s.split()[2] for s in menu if s.startswith("price ")]
        part = checker.aggregate(stock, selected)
        assert part == checker.aggregate(stock, selected[::-1])
        assert part.count("apply retain.") == count - len(selected)
        assert part.count(".walk_bound.") == len(selected)
        assert f"paid remaining -> paid Replay{stock}.prices" in part
        assert first_left in part and "Theorem all_rows" not in part
        for name in selected:
            assert f"exact {name}.walk_bound." in part
        for wrong in [[], selected * 2, [prefix + "1"], ["Price12_999"]]:
            with pytest.raises(ValueError):
                checker.aggregate(stock, wrong)
        full = checker.aggregate(stock, names)
        assert "Definition remaining : list ticket := []" in full
        assert f"Theorem all_rows : paid Replay{stock}.prices." in full
        assert "apply retain." not in full and full.count(".walk_bound.") == count


def test_price_order_preserves_every_original_request_and_needs_each_survivor():
    from pathlib import Path
    from research.uncomputation.tree_clock_tools.checked import check_addresses as checker

    for stock, full, expected in [(11, False, 56), (12, False, 66),
                                  (11, True, 268), (12, True, 603)]:
        basis = checker.price_basis(stock, full)
        assert len(basis) == expected
        stem = "full" if full else "visit"
        path = Path(checker.__file__).with_name(f"{stem}{stock}.txt")
        for line in path.read_text().splitlines():
            if line.startswith("price "):
                _, time, key = line.split()
                covers = {k for k, (cost, _) in basis.items()
                          if cost >= int(time) and len(k) == len(key)
                          and all(x <= y for x, y in zip(key, k))}
                assert covers
                if key in basis:
                    assert covers == {key}
    assert checker.price_basis(11)["6999"] == (196, (9, 9, 9, 6))
    assert "5999" not in checker.price_basis(11)


def test_ordered_prices_discharge_only_certified_rows():
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_addresses as checker

    for stock, prefix, redundant in [(11, "Price", "5999"), (12, "Price12_", "69aaa")]:
        keys = [prefix + key for key in checker.price_basis(stock)]
        for size in [0, 1, len(keys) - 1, len(keys)]:
            code = checker.aggregate(stock, keys[:size], ordered=True)
            assert f"MenuCut.short{stock}_all" in code
            assert code.count("apply retain.") == len(keys) - size
            assert code.count(".walk_bound.") == size
            assert ("Theorem all_rows" in code) == (size == len(keys))
            assert f"paid remaining -> paid Replay{stock}.prices." in code
        with pytest.raises(ValueError):
            checker.aggregate(stock, [prefix + redundant], ordered=True)
