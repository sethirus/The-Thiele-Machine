import json

import pytest

from research.papers.reviews.row_116b import verify


def record():
    return json.loads((verify.HERE / "passages.json").read_text(encoding="utf-8"))


def book():
    return verify.read(verify.BOOK)


def ledger():
    return verify.read(verify.LEDGER)


def printed(entry, text):
    """The reviewed form of a passage that the book prints, whichever it is."""
    forms = [entry["text"]] + ([entry["replacement"]] if "replacement" in entry else [])
    found = [form for form in forms if form in text]
    assert len(found) == 1
    return found[0]


def test_record():
    data = record()
    gain, budget = verify.validate(data)
    verify.check_repository(data, verify.read)
    label = verify.check_ledger(data, ledger())
    assert label in verify.ROWS
    waiting = verify.check_book(data, book())
    assert set(waiting) <= {"B16", "B27"}
    # The list of citations that omits Turing is the one clause the row leaves open.
    assert verify.open_clauses(data, "reviewed") == ["e1"]
    assert verify.open_clauses(data, "replacement") == []
    # The three-bit example: a mean gain of (ln 2)/5 paid for by correlation.
    assert round(gain, 4) == 0.1386 and round(budget, 4) == 0.3819
    # Every fragment is short and every read source carries its version and extent.
    for name, item in data["sources"].items():
        assert item["version"] and item["read"]
        assert all(len(entry["fragment"]) <= verify.LIMIT for entry in item["statements"].values())
    # No clause is recorded as unverified, and none may be without saying what was tried.
    parts = [p for row in data["rows"].values() for p in row["claim"] + row["evidence"]] + data["book"]
    assert all(p["verdict"] != verify.U and p["statements"] for p in parts)


def test_status_follows_the_open_sentences(capsys, monkeypatch):
    data = record()
    label = verify.check_ledger(data, ledger())
    waiting = verify.check_book(data, book())
    assert verify.main([]) == (2 if label == "reviewed" or waiting else 0)
    out = capsys.readouterr().out
    assert f"against the {label} row" in out
    assert ("Book sentences not settled by the sources: none" in out) == (not waiting)
    # With the reviewed row and sentences in place the command cannot report success.
    old_ledger = ledger().replace(data["rows"][label]["text"], data["rows"]["reviewed"]["text"])
    old_book, new_book = book(), book()
    for entry in data["book"]:
        if "replacement" in entry:
            old_book = old_book.replace(entry["replacement"], entry["text"])
            new_book = new_book.replace(entry["text"], entry["replacement"])
    real = verify.read
    pages = {verify.LEDGER: old_ledger, verify.BOOK: old_book}
    monkeypatch.setattr(verify, "read", lambda name: pages.get(name) or real(name))
    assert verify.main([]) == 2
    out = capsys.readouterr().out
    assert "Row clauses not settled by the sources: e1" in out
    assert "Book sentences not settled by the sources: B16, B27" in out
    # One corrected place is not enough.
    pages[verify.BOOK] = new_book
    assert verify.main([]) == 2
    pages[verify.LEDGER] = old_ledger.replace(data["rows"]["reviewed"]["text"], data["rows"]["replacement"]["text"])
    pages[verify.BOOK] = old_book
    assert verify.main([]) == 2
    # With the replacement row and both proposed sentences in place nothing is open.
    pages[verify.BOOK] = new_book
    capsys.readouterr()
    assert verify.main([]) == 0
    assert capsys.readouterr().out.count("sources: none") == 2


def test_only_the_two_recorded_rows_pass():
    data = record()
    old = data["rows"]["reviewed"]["text"]
    new = data["rows"]["replacement"]["text"]
    assert old != new and "(Turing; Bennett;" in new and "(Turing;" not in old
    page = "# Proof map\n\n" + old + "\n| 116c | 23 | another row |\n"
    assert verify.check_ledger(data, page) == "reviewed"
    assert verify.check_ledger(data, page.replace(old, new)) == "replacement"
    for row in (old, new):
        for edited in (row.replace("no charge", "a charge"), row.replace("one heat bath", "two heat baths"),
                       row.replace("Here is the comparison I draw with physics. ", ""),
                       row.replace("; the reading is mine", ""), row.replace("Bub after Szilard", "Szilard"),
                       row.replace("the promise of", "an instance of"), row + " ", ""):
            assert edited != row
            with pytest.raises(ValueError):
                verify.check_ledger(data, page.replace(old, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_ledger(data, page + old + "\n")


@pytest.mark.parametrize("change", [
    "absent", "hash", "link", "fragment", "where", "long", "page", "date", "version", "search", "published",
    "stand_in", "refused", "upgrade", "upgrade_book", "row", "order", "passage", "extra", "same", "unknown",
    "silent", "tried", "unverified", "hypothesis", "hypothesis_row", "quote", "mark", "printed", "stop"])
def test_mutation(change):
    data = record()
    reviewed = data["rows"]["reviewed"]
    passages = {entry["id"]: entry for entry in data["book"]}
    hypotheses = {item["id"]: item for item in data["reading"]["hypotheses"]}
    if change == "absent":
        del data["sources"]["bub2001"]
    elif change == "hash":
        data["sources"]["wolf2018"]["sha256"] = "ab" * 32
    elif change == "link":
        data["sources"]["wolpert_v3"]["link"] = verify.ARX + "1905.05669v1"
    elif change == "fragment":
        data["sources"]["wolpert_v3"]["statements"]["P.analog"]["fragment"] = "analogous to a heat engine"
    elif change == "where":
        data["sources"]["bennett1982"]["statements"]["B.quote"]["where"] = "p. 934, section 5"
    elif change == "long":
        data["sources"]["szilard1964"]["statements"]["S.define"]["fragment"] += " and so on" * 20
    elif change == "page":
        del data["sources"]["wolpert_v3"]["statements"]["P.vapor"]["pdf_page"]
    elif change == "date":
        data["read_on"] = "2026-12-18"
    elif change == "version":
        data["sources"]["wolpert_v3"]["version"] = ""
    elif change == "search":
        del data["sources"]["wolpert_v1"]["absent"]
    elif change == "published":
        del data["unread_versions"]["wolpert_jpa"]
    elif change == "stand_in":
        data["unread_versions"]["szilard1929"]["stands_in"] = "bub2001"
    elif change == "refused":
        del data["refused"][0]
    elif change == "upgrade":
        reviewed["evidence"][0]["verdict"] = verify.Q
    elif change == "upgrade_book":
        passages["B27"]["verdict"] = verify.Q
    elif change == "row":
        reviewed["claim"][2]["text"] = reviewed["claim"][2]["text"].replace("no charge", "a charge")
    elif change == "order":
        reviewed["claim"].reverse()
    elif change == "passage":
        del passages["B27"]["replacement"]
    elif change == "extra":
        passages["B9"]["replacement"] = "Charles Bennett wrote something else."
    elif change == "same":
        passages["B16"]["replacement"] = passages["B16"]["text"] + " "
    elif change == "unknown":
        reviewed["claim"][0]["statements"].append("T.missing")
    elif change == "silent":
        reviewed["claim"][6]["statements"] = []
    elif change == "tried":
        reviewed["claim"][0]["tried"] = ["one request"]
    elif change == "unverified":
        passages["B24"]["verdict"] = verify.U
    elif change == "hypothesis":
        hypotheses["h5"]["status"] = "stated"
    elif change == "hypothesis_row":
        hypotheses["h2"]["row"] = "useful work"
    elif change == "quote":
        hypotheses["h6"]["row"] = "returns to its starting marginal"
    elif change == "mark":
        data["reading"]["marks"].pop()
    elif change == "printed":
        data["reading"]["printed"] = 3
    else:
        data["reading"]["where_the_sources_stop"] = ""
    with pytest.raises(ValueError):
        verify.validate(data)


def test_an_unobtained_source_keeps_its_clause_open():
    data = record()
    part = data["rows"]["reviewed"]["claim"][6]
    part.update(verdict=verify.U, statements=[], tried=["a request that was refused"])
    assert verify.open_clauses(data, "reviewed") == ["s7", "e1"]
    # The fixed table still rejects the record: a verdict cannot be changed without a new review.
    with pytest.raises(ValueError, match="s7"):
        verify.validate(data)
    entry = next(e for e in data["book"] if e["id"] == "B24")
    entry.update(verdict=verify.U, statements=[], tried=["a request that was refused"])
    assert "B24" in verify.check_book(data, book())


def test_book_edit_reopens():
    data = record()
    text = book()
    passages = {entry["id"]: entry for entry in data["book"]}
    waiting = verify.check_book(data, text)
    fixed = text
    for entry in data["book"]:
        if "replacement" in entry:
            fixed = fixed.replace(entry["text"], entry["replacement"])
    assert verify.check_book(data, fixed) == []
    assert [key for key in ("B16", "B27") if passages[key]["text"] in text] == waiting
    # Any other wording of a reviewed sentence is refused, in the reviewed form or the proposed one.
    for key, old, new in (("B9", "fuel value", "work value"), ("B12", "a single run", "many runs"),
                          ("B14", "following Leo Szilard", "following Maxwell"),
                          ("B6", "second kind", "first kind"), ("B24", "one-molecule", "two-molecule"),
                          ("B27", "p.~71", "p.~17"), ("B27", "vaporizes", "evaporates"),
                          ("B16", "Bub after Szilard", "Bub"), ("B16", "one heat bath", "a heat bath")):
        for page in (text, fixed):
            form = printed(passages[key], page)
            assert old in form
            with pytest.raises(ValueError, match=key):
                verify.check_book(data, page.replace(form, form.replace(old, new)))
    # The corrected Sources entry names its version.
    assert "version 3 of August 5, 2025" in passages["B27"]["replacement"]
    assert "version" not in passages["B27"]["text"]


def test_the_comparison_must_stay_marked():
    data = record()
    text = book()
    lines = [line for line in text.splitlines() if "perpetual motion" in line]
    assert len(lines) == 2 and all(any(mark in line for mark in verify.MARKS) for line in lines)
    # A third printing has not been read.
    with pytest.raises(ValueError, match="did not read"):
        verify.check_book(data, text + "\nA wipe is perpetual motion of the second kind.\n")
    # A printing moved away from its mark is refused, even with every reviewed sentence still present.
    sentence = next(entry["text"] for entry in data["book"] if entry["id"] == "B6")
    assert text.count(" " + sentence + " ") == 1
    with pytest.raises(ValueError, match="without a mark"):
        verify.check_book(data, text.replace(" " + sentence + " ", "\n\n" + sentence + "\n\n"))


def test_repository_edit_reopens():
    data = record()
    verify.check_repository(data, verify.read)
    for name, old, new in ((verify.WIPING, "a_wipe_clears_every_round", "a_wipe_clears_one_round"),
                           (verify.ONE_BATH, "doubly stochastic", "stochastic"),
                           (verify.ONE_BATH, "does not specify a heat or work value", "specifies a work value"),
                           (verify.ONE_BATH, "The statement is about means.", "")):
        assert old in verify.read(name)
        with pytest.raises(ValueError):
            verify.check_repository(data, lambda asked: verify.read(asked).replace(old, new) if asked == name
                                    else verify.read(asked))


def test_changed_file_fails_online(monkeypatch):
    monkeypatch.setattr(verify, "check_output", lambda args: b"another file")
    with pytest.raises(ValueError, match="Fetched file differs"):
        verify.online(record())


def test_online_checks_fragments_and_searches(monkeypatch):
    data = record()
    monkeypatch.setattr(verify, "fetch", lambda link: b"file")
    monkeypatch.setattr(verify, "sha256", lambda body: type("D", (), {"hexdigest": lambda self: next(
        digest for _, digest, _ in verify.SOURCES.values() if digest)})())
    monkeypatch.setattr(verify, "SOURCES", {"turing1936": verify.SOURCES["turing1936"]})
    statements = data["sources"]["turing1936"]["statements"]
    pages = {entry["pdf_page"]: entry["fragment"] for entry in statements.values()}
    pages[5] = " ".join(entry["fragment"] for entry in statements.values() if entry["pdf_page"] == 5)
    monkeypatch.setattr(verify, "pdf_text", lambda body, page=None: pages.get(page, "a text with no such words"))
    verify.online(data)
    # A fragment missing from its page, and a word the review recorded as absent, both fail.
    monkeypatch.setattr(verify, "pdf_text", lambda body, page=None: "the machine pays a charge for each erasure")
    with pytest.raises(ValueError, match="was not found"):
        verify.online(data)
    monkeypatch.setattr(verify, "pdf_text", lambda body, page=None: pages.get(page, "a charge on each step"))
    with pytest.raises(ValueError, match="recorded as absent"):
        verify.online(data)
