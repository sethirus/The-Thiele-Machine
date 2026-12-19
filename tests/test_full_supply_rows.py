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
