"""The full-supply route's generators: printed prices, corrections and the menu theorem."""
import pytest

from research.uncomputation.tree_clock_tools.checked import (
    check_full_prices, full_supply_rows as f, local_raises, price_rows)


def test_tickets_come_from_the_full_menu():
    keys = [line.split() for line in (f.HERE / "full12.txt").read_text().splitlines()
            if line.startswith("price ")]
    assert len(keys) == 751
    _, price, key = keys[0]
    assert f.ticket("D" + key) == (int(price), [int(c, 16) for c in key[::-1]])
    with pytest.raises(ValueError, match="positive price"):
        f.ticket("D1")
    with pytest.raises(ValueError):
        f.ticket("X" + key)


def test_long_lists_nest_short_literals():
    entries = [str(i) for i in range(1000)]
    text = f.chunked(entries, 10)
    assert text.startswith("(concat ")
    assert max(len(part) for part in text.replace("(concat ", "[").split("[")) < 60
    assert f.chunked(entries[:10], 10) == local_raises.array(entries[:10])
    # Removing the nesting leaves the same entries in the same order.
    flat = text.replace("(concat ", "").replace("[", "").replace("]", "").replace(")", "").replace(";;", ";")
    assert flat.split(";") == entries


def test_price_proof_names_its_own_corrections(monkeypatch):
    monkeypatch.setattr(f, "tariff", lambda graph, stock, limits: "TARIFF")
    monkeypatch.setattr(f, "walk", lambda graph, stock: "WALK")
    keys = [line.split()[2] for line in (f.HERE / "full12.txt").read_text().splitlines()
            if line.startswith("price ")]
    lifts = {keys[3]: {}, keys[1]: {}}
    with_rows = f.render_twelve({}, "D" + keys[1], lifts)
    assert "nth 1 CertFull12.cases ([],[],[])" in with_rows
    assert "Require CertFull12." in with_rows and "Cert12" not in with_rows.replace("CertFull12", "")
    plain = f.render_twelve({}, "D" + keys[0], lifts)
    price, limits = f.ticket("D" + keys[0])
    plan = ";".join(map(str, limits))
    assert f"Definition task : Bundle.row := ([{plan}],[],[])." in plain
    assert f"Definition target := ({price},[{plan}])." in plain
    # The drawer route's text, apart from the menu and module names.
    monkeypatch.setattr(price_rows, "tariff", lambda graph, stock, limits: "TARIFF")
    monkeypatch.setattr(price_rows, "walk", lambda graph, stock: "WALK")
    drawer = price_rows.render_twelve({1: (0, False, [2]), 2: (1, True, [1])}, "D7aaaa")
    shared = [line for line in drawer.splitlines() if "Cert12" not in line and "target :=" not in line
              and "task : Bundle.row" not in line and "checks g5" not in line]
    assert all(line in f.render_twelve({1: 0, 2: 0}, "D" + keys[0], {}).splitlines() for line in shared)


def test_menu_theorem_lists_every_price_once():
    keys = list(check_full_prices.price_basis(12, full=True))
    assert len(keys) == 603 and len(set(keys)) == 603
    text = check_full_prices.menu(keys)
    assert text.count("apply cons_paid;[exact Price12_") == 603
    assert "Example same_direct : listed = MenuCut.direct12." in text
    assert "344<=length ms" in text and "Print Assumptions first_visit12." in text
    assert "Admitted" not in text and "Axiom" not in text


def test_corrections_total_is_fixed():
    assert (check_full_prices.FIXED["tables"], check_full_prices.FIXED["rows"],
            check_full_prices.FIXED["moves"]) == (124, 17041, 337180)


def test_eleven_prices_bind_their_own_table(monkeypatch):
    from research.uncomputation.tree_clock_tools.checked import check_full_eleven as c
    monkeypatch.setattr(c, "tariff", lambda graph, stock, limits: "TARIFF")
    monkeypatch.setattr(c, "walk", lambda graph, stock: "WALK")
    keys = list(c.price_basis(11, full=True))
    assert len(keys) == c.PRICES == 268 and len(set(keys)) == 268
    price, limits = f.ticket("D" + keys[0], 11, c.MENU)
    plan = ";".join(map(str, limits))
    corrected = c.render({}, keys[0], True)
    assert f"Require D{keys[0]} Loc{keys[0]}." in corrected
    assert f"Address11.corrections D{keys[0]}.task D{keys[0]}.enough Loc{keys[0]}.location" in corrected
    assert f"fst (fst D{keys[0]}.task) = [{plan}]" in corrected
    assert f"Definition target := ({price},fst (fst D{keys[0]}.task))." in corrected
    plain = c.render({}, keys[0], False)
    assert f"Definition task : Bundle.row := ([{plan}],[],[])." in plain
    assert "Example located : Address11.correct task=true." in plain and "Require Loc" not in plain
    assert f"Lemma location : correct D{keys[0]}.task=true." in c.location(keys[0])


def test_eleven_menu_theorem_lists_every_price_once():
    from research.uncomputation.tree_clock_tools.checked import check_full_eleven as c
    keys = list(c.price_basis(11, full=True))
    text = c.menu(keys)
    assert text.count("apply cons_paid;[exact PriceF11_") == 268
    assert "Example same_direct : listed = MenuCut.direct11." in text
    assert "VisitBranch.lower 5 11 251" in text and "369<=length ms" in text
    assert "apply Load11.minimum. apply MenuCut.direct11_all." in text
    assert "Admitted" not in text and "Axiom" not in text
    assert c.FIXED == (89, 1033413, 16705109)


def test_full_extractor_only_switches_the_full_supply_flag():
    text = (f.HERE / "raised_full.cpp").read_text()
    code = [line for line in text.splitlines() if line and not line.startswith("//")]
    assert code == ['#include "raised_rows.cpp"',
                    "static const bool full_menu = (full_supply = true);"]
