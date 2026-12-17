import json

import pytest

from research.papers.reviews.reset_experiments import verify


def record():
    return json.loads((verify.HERE / "passages.json").read_text(encoding="utf-8"))


def book():
    return (verify.ROOT / verify.BOOK).read_text(encoding="utf-8")


def test_record():
    data = record()
    found = verify.validate(data)
    label = verify.check_ledger(data, (verify.ROOT / verify.LEDGER).read_text(encoding="utf-8"))
    assert label in verify.ROWS
    verify.check_book(data, book())
    # The sentence about reported errors is the one the sources do not carry.
    assert verify.open_clauses(data, "reviewed") == ["s2"]
    assert verify.open_clauses(data, "replacement") == []
    # The comparisons the chapter prints.
    assert found["jun full erasure against ln 2"] == 0.0169
    assert found["magnetic bits, five trials"] == 2.1624
    assert found["loop floor at the effective temperature"] == 0.5407
    assert found["bound at nine in ten"] == 0.3681


def test_status_follows_the_open_sentences(capsys, monkeypatch):
    data = record()
    label = verify.check_ledger(data, (verify.ROOT / verify.LEDGER).read_text(encoding="utf-8"))
    waiting = verify.check_book(data, book())
    assert verify.main([]) == (2 if label == "reviewed" or waiting else 0)
    assert "31 comparisons" in capsys.readouterr().out
    # With the replacement row and the proposed sentences in place the command reports nothing open.
    fixed_book = book()
    for entry in data["book"]:
        if "replacement" in entry:
            fixed_book = fixed_book.replace(entry["text"], entry["replacement"])
    pages = {verify.LEDGER: data["rows"]["replacement"]["text"] + "\n", verify.BOOK: fixed_book,
             "passages.json": json.dumps(data)}
    monkeypatch.setattr(verify.Path, "read_text", lambda self, encoding=None: next(
        text for name, text in pages.items() if str(self).endswith(name)))
    assert verify.main([]) == 0
    assert "as written: none" in capsys.readouterr().out


def test_only_the_two_recorded_rows_pass():
    data = record()
    old = data["rows"]["reviewed"]["text"]
    new = data["rows"]["replacement"]["text"]
    page = "# Proof map\n\n" + old + "\n| 73h | 20 | another row |\n"
    assert verify.check_ledger(data, page) == "reviewed"
    assert verify.check_ledger(data, page.replace(old, new)) == "replacement"
    for edited in (old.replace("0.71", "0.70"), old.replace("0.03", "0.02"), old.replace("smaller", "larger"),
                   old.replace("heat or work", "heat"), old + " ", ""):
        with pytest.raises(ValueError):
            verify.check_ledger(data, page.replace(old, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_ledger(data, page + old + "\n")


@pytest.mark.parametrize("change", ["absent", "hash", "link", "fragment", "where", "long", "date", "upgrade",
                                    "published", "row", "order", "passage", "addition", "unknown", "value",
                                    "error", "unit", "moved", "dropped"])
def test_mutation(change):
    data = record()
    reviewed = data["rows"]["reviewed"]
    passages = {entry["id"]: entry for entry in data["book"]}
    if change == "absent":
        del data["sources"]["gaudenzi2017"]
    elif change == "hash":
        data["sources"]["jun2014"]["sha256"] = "ab" * 32
    elif change == "link":
        data["sources"]["dago2026"]["link"] = verify.ARX + "2602.06560v1"
    elif change == "fragment":
        data["sources"]["gavrilov2016"]["statements"]["G.small"]["fragment"] = "below the limit in both wells"
    elif change == "where":
        data["sources"]["jun2014"]["statements"]["J.table"]["where"] = "p. 3, Table I"
    elif change == "long":
        data["sources"]["dago2026"]["statements"]["D.demon"]["fragment"] += " and so on" * 20
    elif change == "date":
        data["read_on"] = "2026-12-18"
    elif change == "upgrade":
        reviewed["claim"][1]["verdict"] = "supported"
    elif change == "published":
        del data["unread_versions"]["gavrilov_prl"]
    elif change == "row":
        reviewed["claim"][0]["text"] = reviewed["claim"][0]["text"].replace("0.71", "0.69")
    elif change == "order":
        reviewed["claim"].reverse()
    elif change == "passage":
        del passages["P10"]["replacement"]
    elif change == "addition":
        passages["P6"]["addition"] = "A further sentence."
    elif change == "unknown":
        reviewed["claim"][2]["statements"].append("G.supplement")
    elif change == "value":
        data["figures"]["jun_full"]["value"] = "0.69"
    elif change == "error":
        data["figures"]["dago_work"]["error"] = "0.05"
    elif change == "unit":
        data["figures"]["spin_total"]["unit"] = ""
    elif change == "moved":
        data["figures"]["hong_five"]["statement"] = "H.kT1"
    else:
        del data["figures"]["gb_large"]
    with pytest.raises(ValueError):
        verify.validate(data)


@pytest.mark.parametrize("name, value, error", [
    ("jun_full", "0.75", "0.03"),      # no longer within its error of ln 2
    ("jun_none", "0.07", "0.03"),      # no longer within two errors of zero
    ("jun_none", "0.02", "0.03"),      # within one error: the chapter says two
    ("gb_large", "0.66", "0.07"),      # no longer below ln 2
    ("dago_work", "0.70", "0.005"),    # above the room-temperature benchmark
    ("dago_work", "0.45", "0.005"),    # far from the floor at the effective temperature
    ("dago_ratio", "0.90", None),      # another effective temperature
    ("hong_five", "1.45", "0.40"),     # would fall inside two errors
    ("hong_set", "1.2", "0.22"),       # would fall outside two errors
    ("spin_total", "1.1828", "0.2"),   # the two parts no longer combine to this error
    ("spin_total", "1.40", "0.3322"),  # the two parts no longer add to this
    ("bead_constant", "0.95", None),   # no longer near ln 2
])
def test_changed_figure_breaks_a_comparison(name, value, error):
    figures = record()["figures"]
    verify.comparisons(figures)
    figures[name]["value"], figures[name]["error"] = value, error
    with pytest.raises(ValueError, match="Comparison"):
        verify.comparisons(figures)


def test_book_edit_reopens():
    data = record()
    text = book()
    waiting = verify.check_book(data, text)
    for entry in data["book"]:
        if "replacement" in entry and entry["id"] in waiting:
            text = text.replace(entry["text"], entry["replacement"])
    assert verify.check_book(data, text) == []
    old = next(entry["text"] for entry in data["book"] if entry["id"] == "P11")
    assert old in text
    with pytest.raises(ValueError, match="P11"):
        verify.check_book(data, text.replace(old, old.replace("0.53", "0.55")))
    # A corrected sentence that is edited again is also caught.
    fixed = next(entry["replacement"] for entry in data["book"] if entry["id"] == "P10")
    with pytest.raises(ValueError, match="P10"):
        verify.check_book(data, text.replace(fixed, fixed.replace("0.25", "0.35")))


def test_changed_file_fails_online(monkeypatch):
    monkeypatch.setattr(verify, "check_output", lambda args: b"another file")
    with pytest.raises(ValueError, match="Fetched file differs"):
        verify.online(record())
