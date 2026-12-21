"""The Sources list has a settled record for every entry (research/papers/sources)."""
import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research/papers/sources"))

import verify  # noqa: E402

RECORDS = json.loads((ROOT / "research/papers/sources/records.json").read_text(encoding="utf-8"))
MENTIONS = json.loads((ROOT / "research/papers/sources/mentions.json").read_text(encoding="utf-8"))


def test_every_entry_has_a_settled_record():
    assert verify.check(RECORDS, MENTIONS) == []


def test_a_sentence_naming_an_author_needs_a_record_or_a_reason():
    sentences = verify.all_sentences(with_lines=True)
    assert verify.unmentioned(RECORDS, MENTIONS, sentences) == []
    # Take away one mention, or one placed claim, and the sentence is reported.
    assert verify.unmentioned(RECORDS, MENTIONS[1:], sentences)
    placed = next(r for r in RECORDS if any(c["where"] != "entry" for c in r["claims"]))
    stripped = [dict(r, claims=[c for c in r["claims"] if c["where"] == "entry"]) if r is placed else r
                for r in RECORDS]
    assert len(verify.unmentioned(stripped, MENTIONS, sentences)) > 0
    assert verify.surname("\\noindent Edwin A. Abbott (1884). Flatland.") == "Abbott"
    assert verify.surname("\\noindent Lester R. Ford Jr. and Selmer M. Johnson (1959). A.") == "Ford"


def test_records_are_refused_when_wrong():
    unread = next(r for r in RECORDS if r["status"] == "unread")
    bad = copy.deepcopy(unread)
    bad["claims"][0]["verdict"] = "supported"
    assert any("unread work cannot support" in p for p in verify.check([bad]))

    read = next(r for r in RECORDS if r["status"] == "read")
    bad = copy.deepcopy(read)
    bad["copy"]["sha256"] = None
    assert any("without a recorded copy" in p for p in verify.check([bad]))

    bad = copy.deepcopy(read)
    bad["claims"][0]["verdict"] = "qualified"
    assert any("qualified" in p for p in verify.check([bad]))

    bad = copy.deepcopy(read)
    bad["entry_sha256"] = "0" * 64
    assert any("no longer in the book" in p for p in verify.check([bad]))
