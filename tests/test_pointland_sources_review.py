import json

import pytest

from research.papers.reviews.pointland_sources import verify


def record():
    return json.loads((verify.HERE / "passages.json").read_text(encoding="utf-8"))


def page(name):
    return (verify.ROOT / name).read_text(encoding="utf-8")


def test_record():
    data = record()
    verify.validate(data)
    row = verify.check_ledger(data, page(verify.LEDGER))
    line = verify.check_line(data, page(verify.BOOK))
    assert row in verify.ROWS and line in verify.LINES
    assert verify.check_spec(data, page(verify.SPEC)) == "reviewed"
    verify.check_book(data, page(verify.BOOK))
    # The film, Spencer-Brown and Kleene were not read, whichever row is printed.
    assert verify.open_clauses(data, "replacement") == ["c4", "c5", "c8"]
    # The reviewed row also credits Anderson and Gouda with a deadline for every pair of arrivals.
    assert verify.open_clauses(data, "reviewed") == ["c4", "c5", "c8", "c19"]
    # Heylighen's paper was read on December 19, so every clause of the remark is settled.
    assert verify.open_parts(data) == []
    for label in verify.ROWS:
        assert len(data["rows"][label]["claim"]) == 24 and len(data["rows"][label]["evidence"]) == 1
    for item in data["sources"].values():
        for entry in item["statements"].values():
            assert len(entry["fragment"]) <= 110


def test_status_stays_open_while_texts_are_unread(capsys, monkeypatch):
    data = record()
    row = verify.check_ledger(data, page(verify.LEDGER))
    assert verify.main([]) == 2
    out = capsys.readouterr().out
    assert f"against the {row} row" in out and "Remark, not settled by the sources: none." in out
    assert ("c19" in out) == (row == "reviewed" or verify.check_line(data, page(verify.BOOK)) == "reviewed")
    # With the replacement in the proof map and in the book the Anderson and Gouda sentence closes.
    # The unread texts still keep the command from reporting success.
    book = page(verify.BOOK)
    for label in verify.LINES:
        book = book.replace(data["ledger_line"][label]["text"], data["ledger_line"]["replacement"]["text"])
    pages = {verify.LEDGER: data["rows"]["replacement"]["text"] + "\n", verify.BOOK: book,
             verify.SPEC: page(verify.SPEC), "passages.json": json.dumps(data)}
    monkeypatch.setattr(verify.Path, "read_text", lambda self, encoding=None: next(
        text for name, text in pages.items() if str(self).endswith(name)))
    assert verify.main([]) == 2
    out = capsys.readouterr().out
    assert "Row P27, not settled by the sources: c4, c5, c8." in out


def test_only_the_two_recorded_rows_pass():
    data = record()
    old = data["rows"]["reviewed"]["text"]
    new = data["rows"]["replacement"]["text"]
    ledger = "# Proof map\n\n" + old + "\n| P28 | 0 | another row |\n"
    assert verify.check_ledger(data, ledger) == "reviewed"
    assert verify.check_ledger(data, ledger.replace(old, new)) == "replacement"
    for edited in (old.replace("Kleene's negation", "Kleene's rule"), old.replace("two signs", "three signs"),
                   old.replace("every pair of arrivals", "some pair of arrivals"),
                   new.replace("never finishes", "finishes late"), old.replace("| cited |", "| shown |"),
                   old + " ", ""):
        with pytest.raises(ValueError):
            verify.check_ledger(data, ledger.replace(old, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_ledger(data, ledger + old + "\n")


def test_only_the_two_recorded_ledger_lines_pass():
    data = record()
    book = page(verify.BOOK)
    forms = [data["ledger_line"][label]["text"] for label in ("reviewed", "replacement")]
    shown = next(form for form in forms if form in book)
    other = forms[1 - forms.index(shown)]
    assert book.count(shown) == 1 and other not in book
    assert verify.check_line(data, book.replace(shown, other)) in verify.LINES
    assert verify.check_line(data, book.replace(shown, other)) != verify.check_line(data, book)
    for edited in (shown.replace("Hegel asks", "Hegel says"), shown.replace("\\par\\smallskip ", " ", 1),
                   shown.replace("Buridan's principle", "Buridan's law")):
        with pytest.raises(ValueError, match="changed"):
            verify.check_line(data, book.replace(shown, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_line(data, book.replace(shown, ""))


def test_any_edit_to_the_remark_reopens():
    data = record()
    spec = page(verify.SPEC)
    remark = data["remark"]["reviewed"]["text"]
    assert spec.count(remark) == 1
    assert verify.check_spec(data, spec) == "reviewed"
    for edited in (remark.replace("Heylighen's", "Spencer-Brown's"),
                   remark.replace("Landauer's and\n", "Landauer's, Szilard's and\n"),
                   remark.replace("flat order", "flat lattice"), remark.replace("\\kind{cited}", "\\kind{shown}"),
                   remark.replace("extra\nlines", "extra lines")):
        assert edited != remark
        with pytest.raises(ValueError, match="changed"):
            verify.check_spec(data, spec.replace(remark, edited))
    with pytest.raises(ValueError, match="missing or repeated"):
        verify.check_spec(data, spec.replace("\\label{spec:pt-every}", "\\label{spec:pt-each}"))
    # A remark placed between the proposition and the reviewed one would be read in its place.
    with pytest.raises(ValueError, match="changed"):
        verify.check_spec(data, spec.replace(remark, "\\begin{remark} Another. \\end{remark}\n" + remark))


@pytest.mark.parametrize("change", [
    "absent", "hash", "link", "fragment", "where", "long", "date", "upgrade", "secondary", "read", "silent",
    "digest", "row", "order", "heading", "unknown", "same", "extra", "listed", "line", "remark", "remark_upgrade",
    "remark_replacement", "passage", "suggestion", "location", "image", "refused", "obligation"])
def test_mutation(change):
    data = record()
    reviewed, replacement = data["rows"]["reviewed"], data["rows"]["replacement"]
    claim = {part["id"]: part for part in reviewed["claim"]}
    parts = {part["id"]: part for part in data["remark"]["reviewed"]["parts"]}
    passages = {entry["id"]: entry for entry in data["book"]}
    if change == "absent":
        del data["sources"]["kripke"]
    elif change == "hash":
        data["sources"]["landauer"]["sha256"] = "ab" * 32
    elif change == "link":
        data["sources"]["bennett2003"]["link"] = "https://arxiv.org/pdf/physics/0210005v1"
    elif change == "fragment":
        marks = data["sources"]["anderson"]["statements"]
        marks["AG.theorem2"]["fragment"] = "Theorem 2: Every arbiter circuit is delay-bounded."
    elif change == "where":
        data["sources"]["scott"]["statements"]["S.undefined"]["where"] = "p. 637, left column"
    elif change == "long":
        data["sources"]["glitch"]["statements"]["G.pulses"]["fragment"] += " and so on" * 10
    elif change == "date":
        data["read_on"] = "2026-12-18"
    elif change == "upgrade":
        claim["c19"]["verdict"] = verify.SUPPORTED
    elif change == "secondary":
        # The encyclopedia article cannot settle the clause about the film.
        claim["c4"]["verdict"] = verify.QUALIFIED
    elif change == "read":
        data["sources"]["kleene"]["read"] = "in full"
    elif change == "silent":
        claim["c8"]["unread"] = []
    elif change == "digest":
        data["sources"]["spencer_brown"]["sha256"] = "cd" * 32
    elif change == "row":
        claim["c8"]["text"] = claim["c8"]["text"].replace("third value", "third and fourth values")
    elif change == "order":
        reviewed["claim"][1], reviewed["claim"][2] = reviewed["claim"][2], reviewed["claim"][1]
    elif change == "heading":
        claim["q1"]["statements"] = ["V.third"]
    elif change == "unknown":
        claim["c6"]["statements"].append("V.page138")
    elif change == "same":
        replacement["claim"][-1]["text"] = claim["c19"]["text"]
    elif change == "extra":
        replacement["claim"][1]["text"] = "Euclid gives a point no parts."
    elif change == "listed":
        data["replacements"][0]["new"] += " in their model"
    elif change == "line":
        data["ledger_line"]["reviewed"]["text"] = data["ledger_line"]["reviewed"]["text"].replace("\\par", "")
    elif change == "remark":
        parts["r3"]["text"] = parts["r3"]["text"].replace("no single push", "no push")
    elif change == "remark_upgrade":
        parts["r4"]["verdict"] = verify.SUPPORTED
    elif change == "remark_replacement":
        data["remark"]["replacement"] = dict(data["remark"]["reviewed"])
    elif change == "passage":
        passages["B7"]["verdict"] = verify.SUPPORTED  # Spencer-Brown was not read
    elif change == "suggestion":
        passages["B9"]["suggested"] = "Another sentence."
    elif change == "location":
        del data["sources"]["kripke"]["statements"]["K.kleene"]["pdf_page"]
    elif change == "image":
        data["sources"]["varela"]["text_layer"] = True
    elif change == "refused":
        data["refused"] = data["refused"][:2]
    else:
        data["obligations"] = ["L-P27"]
    with pytest.raises(ValueError):
        verify.validate(data)


def test_book_edit_reopens():
    data = record()
    book = page(verify.BOOK)
    verify.check_book(data, book)
    # The Wheeler entry is printed in exactly one of its two reviewed forms.
    entry = next(item for item in data["book"] if item["id"] == "B5")
    forms = (entry["text"], entry["suggested"])
    shown = next(form for form in forms if form in book)
    other = forms[1 - forms.index(shown)]
    assert book.count(shown) == 1 and other not in book
    verify.check_book(data, book.replace(shown, other))
    with pytest.raises(ValueError, match="B5"):
        verify.check_book(data, book.replace(shown, "It from bit, on p. 354."))
    quoted = next(item for item in data["book"] if item["id"] == "B4")["text"]
    with pytest.raises(ValueError, match="B4"):
        verify.check_book(data, book.replace(quoted, quoted.replace("p.~8", "p.~9")))


def test_changed_file_fails_online(monkeypatch):
    monkeypatch.setattr(verify, "check_output", lambda args: b"another file")
    with pytest.raises(ValueError, match="Fetched file differs"):
        verify.online(record())


def test_missing_fragment_fails_online(monkeypatch):
    data = record()
    body = b"<p>A <term>line</term> is breadthless length.</p>\n" * 200
    monkeypatch.setattr(verify, "fetch", lambda link: body)
    name = "euclid"
    monkeypatch.setattr(verify, "SOURCES", {name: (verify.SOURCES[name][0], verify.sha256(body).hexdigest(),
                                                   verify.SOURCES[name][2])})
    with pytest.raises(ValueError, match="E.def1 was not found"):
        verify.online(data)


def test_the_remark_is_settled_alone_and_the_row_is_not():
    # The remark's own status is 0; the full status stays 2 while the row waits on three texts.
    assert verify.main(["--remark"]) == 0
    assert verify.main([]) == 2


@pytest.mark.parametrize("change", ["unread", "verdict", "passage", "digest"])
def test_the_remark_reopens_when_heylighen_is_undone(change, monkeypatch):
    data = record()
    part = next(p for p in data["remark"]["reviewed"]["parts"] if p["id"] == "r4")
    if change == "unread":
        part.update(verdict=verify.UNVERIFIED, statements=[], unread=["heylighen"])
        with pytest.raises(ValueError):
            verify.validate(data)  # Heylighen is recorded as read, so it cannot be named as unread
        return
    if change == "verdict":
        part["verdict"] = verify.SUPPORTED  # the qualification is part of the record
    elif change == "passage":
        data["sources"]["heylighen"]["statements"]["HY.principle"]["fragment"] = "distinct causes may have equal effects"
    elif change == "digest":
        data["sources"]["heylighen"]["sha256"] = "ab" * 32
    with pytest.raises(ValueError):
        verify.validate(data)
