import json
import zipfile

import pytest

from scripts import check_source_archives as audit


def test_every_reference_is_bound_to_its_entry():
    refs = {x: e for e in audit.entries(audit.BOOK.read_text()) for x in e["arxiv"]}
    records = json.loads(audit.REPORT.read_text())
    assert refs.keys() | audit.EXTRA == records.keys()
    assert len(refs) == 102
    for key, entry in refs.items():
        r = records[key]
        assert audit.digest(entry["plain"]) == r["entry_sha256"]
        assert (audit.norm(r["title"]) in audit.norm(entry["plain"])) == r["title_in_entry"]


def test_annual_and_monthly_identifiers():
    assert audit.old_number("801.111") == "0801.1110"
    assert audit.old_number("1004.533") == "1004.5330"
    assert audit.old_number("quant-ph/0702094") == "quant-ph/0702094"
    assert audit.location("math/9508218")[1].endswith("/1995.tsv.zip")
    assert audit.location("1102.1612")[1] == "data/2011/1102.xxxx.jsonl"
    assert audit.location("2610.24435")[1] == "data/2026/2610.2xxxx.jsonl"


def test_archive_replay_rejects_gaps_and_duplicates(tmp_path, monkeypatch):
    monkeypatch.setattr(audit, "entries", lambda _: [])
    monkeypatch.setattr(audit, "EXTRA", {"0809.4098", "2610.24435"})
    _, annual = audit.location("0809.4098")
    with zipfile.ZipFile(tmp_path / "2008.tsv.zip", "w") as z:
        z.writestr(annual[:-4], "arxiv_id\ttitle\tauthor_text\tabstract\n809.4098\tA\tB\tC\n")
    month = tmp_path / "2610.2xxxx.jsonl"
    record = json.dumps(dict(id="2610.24435", title="D", authors=["E"], abstract="F")) + "\n"
    month.write_text(record)
    assert set(audit.snapshot(tmp_path, False)) == audit.EXTRA
    month.write_text(record * 2)
    with pytest.raises(ValueError, match="Duplicate"):
        audit.snapshot(tmp_path, False)
    month.write_text("")
    with pytest.raises(ValueError, match="Unresolved"):
        audit.snapshot(tmp_path, False)
