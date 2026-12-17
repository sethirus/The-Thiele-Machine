import json

import pytest

from research.papers.reviews.machine_models import verify


def record():
    return json.loads((verify.HERE / "passages.json").read_text(encoding="utf-8"))


def ledger():
    return (verify.ROOT / verify.LEDGER).read_text(encoding="utf-8")


def test_record():
    data = record()
    verify.validate(data)
    verify.convention()
    label = verify.check_ledger(data, ledger())
    assert label in verify.ROWS
    verify.check_book(data, (verify.ROOT / verify.BOOK).read_text(encoding="utf-8"))
    # The first reviewed row still credits the 1936 appendix; the printed row has no open clause.
    assert verify.open_clauses(data, "reviewed") == ["e3"]
    assert verify.open_clauses(data, "replacement") == []
    assert label == "replacement"


def test_status_is_settled_only_for_the_printed_row(capsys, monkeypatch):
    assert verify.main([]) == 0
    assert "Not settled by the sources: none." in capsys.readouterr().out
    # The earlier row keeps a clause its source does not carry, so it cannot report settled.
    monkeypatch.setattr(verify, "check_ledger", lambda data, page: "reviewed")
    assert verify.main([]) == 2
    assert "Not settled by the sources: e3" in capsys.readouterr().out


def test_only_the_two_recorded_rows_pass():
    data = record()
    old = data["rows"]["reviewed"]["text"]
    new = data["rows"]["replacement"]["text"]
    page = "# Proof map\n\n" + old + "\n| 3c | 1 | another row |\n"
    assert verify.check_ledger(data, page) == "reviewed"
    assert verify.check_ledger(data, page.replace(old, new)) == "replacement"
    for edited in (old.replace("partial functions", "functions"), old.replace("in 1937", "in 1936"),
                   old + " ", ""):
        with pytest.raises(ValueError):
            verify.check_ledger(data, page.replace(old, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_ledger(data, page + old + "\n")


@pytest.mark.parametrize("change", ["absent", "hash", "link", "fragment", "where", "long", "date",
                                    "upgrade", "read", "silent", "register", "page", "row", "order", "passage",
                                    "unknown"])
def test_mutation(change):
    data = record()
    reviewed = data["rows"]["reviewed"]
    if change == "absent":
        del data["sources"]["church1936"]
    elif change == "hash":
        data["sources"]["turing1937"]["sha256"] = "ab" * 32
    elif change == "link":
        data["sources"]["coq_equivalence"]["link"] += "x"
    elif change == "fragment":
        data["sources"]["turing1937"]["statements"]["T37.total"]["fragment"] = "A partial function f(n)"
    elif change == "where":
        data["sources"]["turing1937"]["statements"]["T37.informal"]["where"] = "p. 162"
    elif change == "long":
        data["sources"]["turing1936"]["statements"]["T36.outline"]["fragment"] += " and so on" * 20
    elif change == "date":
        data["read_on"] = "2026-12-18"
    elif change == "upgrade":
        reviewed["evidence"][2]["verdict"] = "supported"
    elif change == "read":
        data["sources"]["shepherdson1963"]["read"] = ""
    elif change == "silent":
        reviewed["evidence"][1]["unread"] = ["shepherdson1963"]
    elif change == "register":
        data["sources"]["shepherdson1963"]["statements"]["SS.proved"]["fragment"] = (
            "all total recursive functions are computable by the URM")
    elif change == "page":
        data["sources"]["shepherdson1963"]["statements"]["SS.tape"]["where"] = "p. 236"
    elif change == "row":
        reviewed["claim"][3]["text"] = reviewed["claim"][3]["text"].replace("partial ", "")
    elif change == "order":
        reviewed["evidence"].reverse()
    elif change == "passage":
        del data["book"][1]["replacement"]
    else:
        reviewed["claim"][0]["statements"].append("T37.missing")
    with pytest.raises(ValueError):
        verify.validate(data)


def test_book_edit_reopens():
    data = record()
    book = (verify.ROOT / verify.BOOK).read_text(encoding="utf-8")
    # The book prints exactly one of the two reviewed forms of the sentence.
    forms = (data["book"][1]["text"], data["book"][1]["replacement"])
    printed = next(form for form in forms if form in book)
    other = forms[1 - forms.index(printed)]
    assert book.count(printed) == 1 and other not in book
    verify.check_book(data, book.replace(printed, other))
    with pytest.raises(ValueError, match="B2"):
        verify.check_book(data, book.replace(printed, "Turing proved that match in 1936."))


def test_changed_file_fails_online(monkeypatch):
    monkeypatch.setattr(verify, "check_output", lambda args: b"another file")
    with pytest.raises(ValueError, match="Fetched file differs"):
        verify.online(record())
