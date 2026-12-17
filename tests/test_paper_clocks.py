"""Match section 6, cell by cell, with the numbered Coq statements."""
from pathlib import Path
import re

import pytest

from scripts import check_closure as gate

CHECKED = Path("research/uncomputation/tree_clock_tools/checked")
SOURCE = gate.ROOT / "research/papers/room_time_erasure.tex"
PROOFS = {
    "FirstRows": "PAPER-CLOCKS",
    "Small": "TREE-CARDS",
    "Nine": "TREE-PHOTO",
    "Finish10": "TREE-PHOTO",
    "Finish11": "TREE-PHOTO",
    "Finish12": "TREE-PHOTO",
    "Five": "TREE-PHOTO",
    "Six": "TREE-NINE",
    "Short10": "TREE-TEN",
}


def printed(source):
    section = source.split(r"\label{sec:exacttree}")[1]
    body = section.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = []
    for line in body.strip().splitlines():
        assert line.endswith(r"\\")
        fields = line[:-2].split("&")
        assert len(fields) == 9 and not fields[4]
        for side in (fields[:4], fields[5:]):
            if any(side):
                h, s, visit, alone = side
                rows.append((int(h), int(s), int(visit), None if alone == "--" else int(alone)))
    return rows


def check_rows(source, modules):
    endpoints = set()
    statements = []
    for text in modules.values():
        definition = re.search(r"Definition exact_times .*?\.\n", text, re.S)
        if definition:
            endpoints.add(" ".join(definition[0].split()))
        for match in re.finditer(
                r"^Theorem time(\d+)_(\d+) : exact_times (\d+) (\d+) (\d+) "
                r"(?:None|\(Some (\d+)\))\.$", text, re.M):
            h, s, a, b, visit, alone = match.groups()
            assert (h, s) == (a, b)
            statements.append((int(h), int(s), int(visit), None if alone is None else int(alone)))
    assert len(endpoints) == 1
    rows = printed(source)
    assert len(rows) == len(set((h, s) for h, s, _, _ in rows)) == 18
    assert sorted(rows) == sorted(statements)


def modules():
    return {name: (gate.ROOT / CHECKED / (name+".v")).read_text() for name in PROOFS}


def test_each_row_matches_both_endpoints():
    check_rows(SOURCE.read_text(), modules())


def test_price_and_impossibility_have_distinct_checks():
    source = SOURCE.read_text()
    proofs = modules()
    for wrong in ("6&9&532&--", "6&9&531&0", "5&8&190&429"):
        with pytest.raises(AssertionError):
            check_rows(source.replace("6&9&531&--", wrong), proofs)
    with pytest.raises(AssertionError):
        check_rows(source, {**proofs, "Nine": proofs["Nine"].replace("None => True", "None => False")})
    with pytest.raises(AssertionError):
        check_rows(source, {**proofs, "FirstRows": ""})


def test_proof_files_are_bound_to_the_replay():
    review = gate.REVIEWS["PAPER-CLOCKS"]
    for module, owner in PROOFS.items():
        assert str(CHECKED / (module + ".v")) in gate.REVIEWS[owner].files
        assert owner == "PAPER-CLOCKS" or owner in review.requires
