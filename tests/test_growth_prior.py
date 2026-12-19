import json

import pytest

from research.frame.growth.prior import verify

OPEN = ["growth-corrections", "growth-journal"]


def record():
    return json.loads((verify.HERE / "sources.json").read_text())


def write_up():
    return (verify.HERE / "README.md").read_text()


def test_record():
    data = record()
    verify.validate(data)
    verify.scope()
    verify.cases()
    verify.write_up(data, write_up())
    assert verify.open_clauses(data) == OPEN


def test_status_is_two_while_a_clause_is_open(capsys):
    assert verify.main([]) == 2
    assert "Not verified: " + ", ".join(OPEN) in capsys.readouterr().out


def test_status_is_zero_only_when_every_clause_is_closed(tmp_path, monkeypatch):
    data, text = record(), write_up()
    for name in OPEN:
        data["clauses"][name].update(status="verified", needs=[])
    (tmp_path / "sources.json").write_text(json.dumps(data))
    (tmp_path / "README.md").write_text(text)
    monkeypatch.setattr(verify, "HERE", tmp_path)
    assert verify.main([]) == 0
    data["clauses"]["reserve-cutoff"].update(status="not verified", needs=["rothblum_whittle_1982"])
    (tmp_path / "sources.json").write_text(json.dumps(data))
    # the write-up leaves the reopened clause unmarked
    with pytest.raises(ValueError, match="reserve-cutoff"):
        verify.main([])
    (tmp_path / "README.md").write_text(text + "\n`reserve-cutoff`: not verified\n")
    assert verify.main([]) == 2


@pytest.mark.parametrize("change", [
    "absent", "line", "version", "link", "date", "digest", "screen", "refusal", "unread", "search",
    "rounding", "closed", "silent", "unrecorded", "unquoted", "verdict", "aspect", "bare", "unused", "outside",
    "late", "reopened"])
def test_record_mutation(change):
    data = record()
    if change == "absent":
        del data["papers"]["zijm"]
    elif change == "line":
        data["papers"]["bui"]["statements"]["6:339"] = "const λn ≤ kΣn k ≤ const λn"
    elif change == "version":
        data["papers"]["bondarenko"]["version"] = "math/0606047v1"
    elif change == "link":
        data["papers"]["bjorner"]["link"] += "x"
    elif change == "date":
        data["read"] = "2026-12-16"
    elif change == "digest":
        data["papers"]["skomra"]["sha256"] = data["papers"]["skomra"]["sha256"][:-2]
    elif change == "screen":
        del data["screened"]["sladky2"]["words"]["ceil"]
    elif change == "refusal":
        del data["refused"]["epubs.siam.org"]
    elif change == "unread":
        data["unread"]["rothblum_whittle_1982"]["tried"] = ""
    elif change == "search":
        data["searches"].pop()
    elif change == "rounding":
        # a mention of rounding in a growth source has to be read first
        data["rounding"]["bui"]["ceil"] = 1
    elif change == "closed":
        # an unread source cannot support a verified clause
        data["clauses"]["growth-journal"]["status"] = "verified"
    elif change == "silent":
        # an open clause has to name what is missing
        data["clauses"]["growth-corrections"]["needs"] = []
    elif change == "unrecorded":
        data["clauses"]["growth-base"]["prior"].append(["zijm", "66:2886"])
    elif change == "unquoted":
        data["clauses"]["reserve-families"]["local"].append(
            ["research/frame/ReserveDesk.lean", "theorem gap (hm : 3 ≤ m) :"])
    elif change == "verdict":
        data["clauses"]["reserve-families"]["verdict"] = "new"
    elif change == "aspect":
        # every obligation needs a clause on each of the five aspects
        for row in data["clauses"].values():
            if row["obligation"] == "DESK-RESERVE" and row["aspect"] == "range":
                row["aspect"] = "constants"
    elif change == "bare":
        data["clauses"]["reserve-cutoff"]["prior"] = []
    elif change == "late":
        # a paper read on December 19 keeps that date
        data["papers"]["bn09"]["read"] = "2026-12-17"
    elif change == "reopened":
        # a verified clause cannot quietly rest on a paper that was dropped
        del data["papers"]["bn09"]
    elif change == "unused":
        for row in data["clauses"].values():
            row["prior"] = [pair for pair in row["prior"] if pair[0] != "pham"]
    else:
        data["clauses"]["growth-journal"]["needs"].append("another_paper")
    with pytest.raises(ValueError):
        verify.validate(data)


@pytest.mark.parametrize("old, new", [
    ("`growth-journal` | not verified", "`growth-journal` | verified"),
    ("`reserve-cutoff`", "the cutoff"),
    ("A search can document what it found", "The search was exhaustive"),
    ("## What this does not establish", "## Scope"),
    ("were not found.", "were not found. Both are new."),
    ("www.ams.org", "one host"),
    ("2104.13073v3", "2104.13073"),
])
def test_write_up_mutation(old, new):
    data, text = record(), write_up()
    assert old in text
    with pytest.raises(ValueError):
        verify.write_up(data, text.replace(old, new))


def page_text(statements):
    """A text with the recorded lines in their places and nothing else."""
    last = max(int(key.split(":")[1]) for key in statements)
    rows, pages = [""] * last, {}
    for key, row in statements.items():
        page, n = map(int, key.split(":"))
        rows[n-1] = row
        pages[n] = page
    breaks = {min(n for n, q in pages.items() if q == page) for page in set(pages.values())}
    text, page = "", 1
    for n, row in enumerate(rows, 1):
        # put each form feed just before the first recorded line of its page
        while n in breaks and page < pages[n]:
            text += "\f"
            page += 1
        text += row + ("\n" if n < len(rows) else "")
    return text


def test_unquoted_change_fails_full_check(monkeypatch):
    data = record()
    kept = data["papers"]["bui"]["statements"]
    text = page_text(kept)
    assert {key: verify.lines(text)[key] for key in kept} == kept

    def fake(args, input=None):
        return b"another file" if args[0] == "curl" else text.encode()
    monkeypatch.setattr(verify, "check_output", fake)
    with pytest.raises(ValueError, match="Full text differs for bui"):
        verify.validate(data, online=True)


def test_changed_line_fails_full_check(monkeypatch):
    data = record()
    kept = dict(data["papers"]["bui"]["statements"])
    kept["6:337"] = "Theorem 3. If λ > 0 then there exists a real number r so that for every n,"
    text = page_text(kept)

    def fake(args, input=None):
        return b"another file" if args[0] == "curl" else text.encode()
    monkeypatch.setattr(verify, "check_output", fake)
    with pytest.raises(ValueError, match="bui 6:337 lacks"):
        verify.validate(data, online=True)


def test_local_statement_change_is_seen(tmp_path):
    for path in verify.LOCAL:
        target = tmp_path / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text((verify.ROOT / path).read_text())
    verify.scope(tmp_path)
    lean = tmp_path / "research/frame/DeskGrowth.lean"
    lean.write_text(lean.read_text().replace("∀ t ≥ d + Fintype.card S,", "∀ t ≥ d,"))
    with pytest.raises(ValueError, match="DeskGrowth.lean lacks"):
        verify.scope(tmp_path)
    lean.unlink()
    with pytest.raises(FileNotFoundError):
        verify.scope(tmp_path)


def test_degree_from_classes_and_chains():
    # one class of radius two above another: degree two, exponent one
    assert verify.degree(((2, 1), (0, 2))) == (2, 2)
    assert verify.degree(((2, 0), (0, 2))) == (2, 1)
    # a class of smaller radius on the chain does not count
    assert verify.degree(((2, 1, 0), (0, 1, 1), (0, 0, 2))) == (2, 2)
    n, buttons, base, power = verify.DESKS["four places"]
    top, found = verify.order(n, buttons)
    assert abs(top - base) < 1e-9 and found == power


def test_rounding_reduction_loses_a_power_only_at_base_one():
    n, buttons, _, _ = verify.DESKS["first desk, two tickets"]
    assert verify.widths(n, buttons, 30)[1:] == [2]*30
    loose = verify.widths(n, buttons, 30, extra=1)
    assert loose[30] - loose[29] >= 1
    n, buttons, base, _ = verify.DESKS["three halves"]
    tight, loose = verify.widths(n, buttons, 30), verify.widths(n, buttons, 30, extra=1)
    assert all(a <= b < 3*a for a, b in zip(tight, loose))


def test_whole_reserves_are_primitive_period_vectors():
    assert verify.primitive(verify.book(2), [2]*4) == [3, 7, 5, 6]
    assert verify.primitive(verify.second(0), [2]*4) == [3, 4, 6, 5]
    for m in range(2, 8):
        u = verify.primitive(verify.book(m), [2]*(m+2))
        assert 3*max(u) == 5*2**m + (-1)**m and max(u) < 3*min(u)
    for p in range(6):
        u = verify.primitive(verify.second(p), [2]*(p+4))
        assert max(u) == 2*min(u)
    lists, out = verify.path(4)
    assert verify.primitive(lists, out) == [81, 54, 36, 24, 16]
    # a vertex with no arrivals has no positive balanced vector
    with pytest.raises(ValueError):
        verify.primitive([[], [0, 1]], [1, 2])
