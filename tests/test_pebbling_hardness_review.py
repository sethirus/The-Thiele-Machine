"""The review of T24 and spec:hard must fail when a claim or its evidence changes."""
from hashlib import sha256
import json

import pytest

from research.papers.reviews.pebbling_hardness import verify

T24, HARD, VISIT = verify.CLAIMS


def record():
    return json.loads((verify.HERE / "passages.json").read_text())


def clause(data, name, key):
    return next(item for item in data["claims"][name]["clauses"] if item["id"] == key)


def test_record():
    verify.validate(record())
    verify.cases()


def test_every_read_file_and_no_other_supplies_passages():
    data = record()
    read = {name for name, source in data["sources"].items() if source["passages"]}
    assert read == {"chan-arxiv-v1", "chan-focs-author-copy", "demaine-liu-arxiv-v1"}
    assert data["sources"]["glt-siam-1980"]["status"] == "not read"
    assert max(len(item["fragment"]) for source in data["sources"].values()
               for item in source["passages"].values()) <= verify.LIMIT


@pytest.mark.parametrize("change", [
    "absent", "digest", "long", "page", "unread", "quoted", "orphan", "unknown",
    "verdict", "unqualified", "baseless", "pin", "date", "attempts"])
def test_record_mutation(change):
    data = record()
    chan = data["sources"]["chan-arxiv-v1"]
    glt = data["sources"]["glt-siam-1980"]
    if change == "absent":
        del data["sources"]["chan-focs-author-copy"]
    elif change == "digest":
        chan["sha256"] = "ab" * 32
    elif change == "long":
        chan["passages"]["thm-3.2"]["fragment"] += " to decide whether G can be reversibly pebbled"
    elif change == "page":
        chan["passages"]["thm-3.4-a"]["page"] = 59
    elif change == "unread":
        glt["status"] = "read"
    elif change == "quoted":
        glt["passages"]["theorem"] = dict(where="Theorem 1", page=1, fragment="is complete",
                                          says="The pebbling problem is complete.")
    elif change == "orphan":
        chan["passages"]["extra"] = dict(chan["passages"]["scope"])
    elif change == "unknown":
        clause(data, T24, "T24.3")["passages"].append("glt-siam-1980:theorem")
    elif change == "verdict":
        clause(data, T24, "T24.5")["verdict"] = "supported"
    elif change == "unqualified":
        del clause(data, HARD, "hard.2")["qualification"]
    elif change == "baseless":
        del clause(data, HARD, "hard.3")["argued"]
    elif change == "pin":
        data["pins"]["research/frame/VisitReduction.lean"] = "cd" * 32
    elif change == "date":
        data["read"] = "2026-12-18"
    else:
        glt["attempts"] = glt["attempts"][:1]
    with pytest.raises(ValueError):
        verify.validate(data)


@pytest.mark.parametrize("name,old,new", [
    (T24, "PSPACE-complete", "PSPACE-hard"),
    (T24, "reach the target", "leave the target alone"),
    (T24, "arbitrary graphs", "graphs with two inputs to a place"),
    (T24, "has the same complexity", "is easier"),
    (T24, "were not checked line by line", "were checked line by line"),
    (HARD, "a graph of fan-in two", "a graph of fan-in three"),
    (HARD, "with one sink", "with any number of sinks"),
    (HARD, "Theorem 3.2", "Theorem 3.4"),
    (HARD, "as Chan and his coauthors report it", "Theorem 1"),
    (HARD, "in finite time", "in polynomial time"),
    (HARD, "all of PSPACE", "all of NP"),
    (VISIT, "with gap two", "with gap one"),
    (VISIT, "$S-2$ places", "$S-1$ places"),
    (VISIT, "the $n+1$ levels", "the $2^n$ levels"),
])
def test_an_edit_to_a_claim_ends_the_review(name, old, new):
    data, texts = record(), verify.claim_texts()
    assert texts[name].count(old) == 1
    texts[name] = texts[name].replace(old, new)
    with pytest.raises(ValueError, match="differs from the wording reviewed"):
        verify.validate(data, texts)


@pytest.mark.parametrize("name", verify.CLAIMS)
def test_added_or_dropped_sentences_end_the_review(name):
    data, texts = record(), verify.claim_texts()
    longer = dict(texts)
    longer[name] += " One more sentence."
    shorter = dict(texts)
    removed = next(form for item in data["claims"][name]["clauses"]
                   if item["verdict"] != "format"
                   for form in (item["text"], *item.get("proposed", []))
                   if texts[name].count(form) == 1)
    shorter[name] = verify.flat(texts[name].replace(removed, ""))
    for changed in (longer, shorter):
        with pytest.raises(ValueError, match="differs from the wording reviewed"):
            verify.check_claims(data, changed)


def test_each_proposed_wording_is_accepted_and_nothing_near_it():
    data, texts = record(), verify.claim_texts()
    count = 0
    adopted = dict(texts)
    for name, claim in data["claims"].items():
        for item in claim["clauses"]:
            for option in item.get("proposed", []):
                # The printed text holds exactly one of the two reviewed forms.
                assert option != item["text"]
                printed, other = ((option, item["text"]) if option in texts[name]
                                  else (item["text"], option))
                assert texts[name].count(printed) == 1
                one = dict(texts)
                one[name] = texts[name].replace(printed, other)
                verify.check_claims(data, one)
                near = dict(texts)
                near[name] = texts[name].replace(printed, other + " Perhaps.")
                with pytest.raises(ValueError):
                    verify.check_claims(data, near)
                adopted[name] = adopted[name].replace(printed, option)
                count += 1
    verify.check_claims(data, adopted)
    assert adopted == texts
    assert count == 8


def test_match_tries_every_alternative():
    clauses = [dict(text="a b", proposed=["a"]), dict(text="b c")]
    assert verify.match("a b c", clauses)
    assert verify.match("a b b c", clauses)
    assert not verify.match("a b c d", clauses)
    assert not verify.match("a b cd", clauses)
    assert not verify.match("a", clauses)


VOLUMES = (verify.BOOK, "monograph/workings.tex")


def copy_book(tmp_path, old, new):
    """Copy the book and its companion volume, editing every copy of the passage."""
    found = 0
    for volume in VOLUMES:
        text = (verify.ROOT / volume).read_text()
        assert text.count(old) <= 1
        found += text.count(old)
        target = tmp_path / volume
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text.replace(old, new))
    assert found >= 1
    return tmp_path


@pytest.mark.parametrize("old,new", [
    ("and Vinyals, not read in the original.", "and Vinyals, read in the original."),
    ("pp. 513--524", "pp. 513--526"),
    ("leave just that answer on the board", "reach that answer"),
    ("proved a hardness result for the ordinary game", "proved the ordinary game easy"),
    ("Theorem 3.2 (Theorem 3 of the conference paper), that deciding", "Theorem 3.1 (Theorem 3 of the conference paper), that deciding"),
])
def test_an_edit_to_the_book_passages_or_sources_ends_the_review(tmp_path, old, new):
    root = copy_book(tmp_path, old, new)
    with pytest.raises(ValueError, match="is absent from"):
        verify.check_context(record(), root)


def test_the_printed_ledger_must_agree_with_the_row(tmp_path):
    texts = verify.claim_texts()
    verify.check_ledger(texts)
    root = copy_book(tmp_path, "this decision problem is PSPACE-complete. That means",
                     "this decision problem is PSPACE-hard. That means")
    with pytest.raises(ValueError, match="disagree on T24"):
        verify.check_ledger(texts, root)


def test_readme_must_carry_the_same_table():
    data = record()
    text = (verify.HERE / "README.md").read_text()
    row = next(line for line in verify.table(data).splitlines() if "hard.2" in line)
    assert row in text
    with pytest.raises(ValueError, match="README table differs"):
        verify.validate(data, readme=text.replace(row, row.replace(" with qualification", "")))
    with pytest.raises(ValueError, match="does not identify"):
        verify.validate(data, readme=text.replace(data["sources"]["chan-arxiv-v1"]["sha256"], ""))


def test_refetched_bytes_must_be_the_edition_read(monkeypatch):
    data = record()
    with pytest.raises(ValueError, match="Wrong edition of chan-arxiv-v1"):
        verify.check_files(data, get=lambda url: b"%PDF-1.5 another edition")
    # Right digest, but the recorded fragment is missing from its page.
    raw = b"stand-in for a file"
    for source in data["sources"].values():
        if source["status"] != "not read":
            source.update(sha256=sha256(raw).hexdigest(), bytes=len(raw))
    monkeypatch.setattr(verify.subprocess, "check_output",
                        lambda *args, **kwargs: "\f".join(["nothing here"] * 60).encode())
    with pytest.raises(ValueError, match="is not on page"):
        verify.check_files(data, get=lambda url: raw)


def test_a_local_copy_is_checked_by_digest(tmp_path):
    wrong = tmp_path / "copy.pdf"
    wrong.write_bytes(b"%PDF-1.5 not the file")
    with pytest.raises(ValueError, match="Wrong edition"):
        verify.check_files(record(), {"chan-focs-author-copy": wrong})


def test_rules_are_the_ones_the_paper_states():
    # Section 2.3: the three-place line is visited with two and left alone with three.
    line = (0, 1, 2)
    assert verify.price(line, 2, alone=False) == 2
    assert verify.price(line, 2, alone=True) == 3
    assert verify.price(line, 2, alone=True, standard=True) == 2
    # Theorem 3.3 at heights one to three, and the visiting stock h+2 the book states.
    for h, clean in ((1, 3), (2, 5), (3, 6)):
        graph = verify.tree(h)
        assert verify.price(graph, len(graph) - 1, alone=True) == clean
        assert verify.price(graph, len(graph) - 1, alone=False) == h + 2
        assert verify.price(verify.pyramid(h), len(verify.pyramid(h)) - 1, alone=True) == clean
    # A sliding move would change prices: one edge costs two here.
    assert verify.price((0, 1), 1, alone=False, standard=True) == 2
