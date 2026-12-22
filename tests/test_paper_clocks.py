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


def minimum_room_rows(book, spec, paper):
    """The smallest visiting stock need not suffice for a clean finish."""
    exact = printed(paper)
    check_rows(paper, modules())
    expected = []
    for h in range(1, 7):
        # The minimum stocks follow from the independent threshold theorem.
        clean_stock = h + next(i for i, g in enumerate((0, 0, 1, 5, 133)) if g >= h)
        visit_stock = h - 1 + next(i for i, g in enumerate((0, 0, 1, 5, 133)) if g >= h + 1)
        times = {s: (r, c) for height, s, r, c in exact if height == h}
        clean = times[clean_stock][1]
        assert clean is not None
        expected.append((h, visit_stock, times[visit_stock][0], clean_stock, clean))

    block = book.split(r"\label{tree-exact-clocks}")[1].split(r"\end{tabular}")[0]
    fields = []
    for label in ("height", "reach: pennies", "reach: ticks", "root alone: pennies", "root alone: ticks"):
        line, = (row for row in block.splitlines() if row.startswith(label + " &"))
        fields.append([int(x) for x in line.replace("{,}", "").rstrip("\\").split("&")[1:]])
    assert list(zip(*fields, strict=True)) == expected
    floors = spec.split(r"\label{spec:tree-floors}")[1].split(r"\end{enumerate}")[0]
    visit, visit_stock, clean, clean_stock = re.search(
        r"a reach takes \$([\d,]+)\$ ticks in \$([\d,]+)\$\s+"
        r"pennies and the root alone takes \$([\d,]+)\$ ticks in \$([\d,]+)\$ pennies", floors
    ).groups()
    for column, line in enumerate((visit_stock, visit, clean_stock, clean), start=1):
        assert list(map(int, line.split(","))) == [row[column] for row in expected]
    note = spec.split(r"\label{spec:tree-poly-reading}")[1].split(r"\end{remark}")[0]
    times = note.split("finds ")[1].split(" for $h=")[0]
    assert [int(x) for x in re.findall(r"\$(\d+)\$", times)] == fields[4][:4]


def test_least_space_rows_in_book_and_spec():
    book = (gate.ROOT / gate.WORKINGS).read_text()
    spec = (gate.ROOT / gate.SPEC).read_text()
    paper = SOURCE.read_text()
    minimum_room_rows(book, spec, paper)
    # 402 is a legal visit one place above the minimum. It cannot replace 531.
    with pytest.raises(AssertionError):
        minimum_room_rows(book.replace("190 & 531", "190 & 402"), spec, paper)
    with pytest.raises(AssertionError):
        minimum_room_rows(book, spec.replace("155,429,1001", "155,429,783"), paper)


def test_other_polynomial_bound_uses_levels_and_same_endpoint():
    from research.frame import check_tree_comparison as replay

    book = (gate.ROOT / gate.BOOK).read_text()
    spec = (gate.ROOT / gate.SPEC).read_text()
    paper = SOURCE.read_text()
    note = spec.split(r"\label{spec:tree-poly-reading}")[1].split(r"\end{remark}")[0]
    link = f"{replay.REV}/projects/{replay.TREE}/CBT.lean"
    assert all(link in doc for doc in (book, note, paper))
    assert "I found no statement of this" not in note
    assert "$H=h+1$" in note and "$n^2+1$ boards" in note
    assert r"$3^{h+\lceil\log_2(h+1)\rceil}$" in note
    assert r"$3^{H+\lceil\log_2 H\rceil-1}$" in paper
    assert r"\cite{yokotree}" in paper and r"\bibitem{yokotree}" in paper
    clean = {}
    for h, stock, _, ticks in printed(paper):
        if ticks is not None:
            clean[h] = min(clean.get(h, (stock, ticks)), (stock, ticks))
    assert clean[4] == (7, 155)
    for h, (stock, ticks) in clean.items():
        levels = h + 1
        # Rb is the minimum stock. In particular the external upper bound
        # on stock must hold for the actual least feasible rows in section 6.
        cap = levels + (levels - 1).bit_length()
        assert stock <= cap
        assert ticks <= 3**(stock-1) <= 3**(cap-1)
        if h == 4:
            assert (3**(stock-1), 3**(cap-1)) == (729, 2187)


def test_source_change_blocks_external_lean_build(monkeypatch):
    from research.frame import check_tree_comparison as replay

    calls = []

    def altered(command, **kwargs):
        calls.append(command)
        return b"changed"

    monkeypatch.setattr(replay.subprocess, "check_output", altered)
    with pytest.raises(ValueError, match="Source mismatch.*Game.lean"):
        replay.check()
    assert len(calls) == 1 and calls[0][:2] == ["gh", "api"]
