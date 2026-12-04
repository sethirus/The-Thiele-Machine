"""The source checker reads the book's Sources the way it says it does.

These tests use no network. They check that the checker finds the entries,
their arXiv numbers and their DOIs, and that its comparison of a registered
title and author against an entry accepts what it should and flags what it
should. The lookups themselves are run by hand: scripts/check_sources.py.
"""
from __future__ import annotations

from pathlib import Path

from scripts import check_sources

ROOT = Path(__file__).resolve().parents[1]

SAMPLE = r"""
\section*{Sources}

\noindent Richard Kr\'a\v{l}ovi\v{c} (2004). Time and space complexity of reversible pebbling. RAIRO Theoretical Informatics and Applications 38(2), pp. 137--161. \href{https://doi.org/10.1051/ita:2004008}{DOI: 10.1051/ita:2004008}. Earlier in SOFSEM 2001.

\noindent Joel David Hamkins and Theodor Nenu (2026). Did Turing prove the undecidability of the halting problem? Journal of Logic and Computation 36(1), exaf075. \href{https://doi.org/10.1093/logcom/exaf075}{DOI: 10.1093/logcom/exaf075}; \href{https://arxiv.org/abs/2407.00680}{arXiv: 2407.00680}. What Turing proved in 1936.

\noindent Federal Aviation Administration (2026). 25-Hour Cockpit Voice Recorder (CVR) Requirement. \href{https://www.govinfo.gov/example.htm}{govinfo.gov}.
"""


def test_entries_are_read_with_their_numbers() -> None:
    found = check_sources.entries(SAMPLE)
    assert len(found) == 3
    first, second, third = found
    assert first["year"] == 2004 and first["doi"] == ["10.1051/ita:2004008"] and first["arxiv"] == []
    assert "Kralovic" in first["authors"]
    assert second["arxiv"] == ["2407.00680"] and second["doi"] == ["10.1093/logcom/exaf075"]
    assert second["title"] == "Did Turing prove the undecidability of the halting problem"
    assert third["links"] == ["https://www.govinfo.gov/example.htm"] and not third["doi"]


def test_a_registered_title_and_author_are_held_against_the_entry() -> None:
    _, entry, _ = check_sources.entries(SAMPLE)
    assert check_sources.title_matches("Did Turing prove the undecidability of the halting problem?", entry)
    assert check_sources.author_matches(["Joel David Hamkins", "Theodor Nenu"], entry)
    assert not check_sources.title_matches("Measurement and Macroscopicity in Quantum Measurement Theory", entry)
    assert not check_sources.author_matches(["Gregg Jaeger"], entry)


def test_accents_do_not_hide_an_author() -> None:
    entry = check_sources.entries(SAMPLE)[0]
    assert check_sources.author_matches(["Král’ovič"], entry) or check_sources.author_matches(["Richard Královič"], entry)


def test_the_book_has_sources_to_check() -> None:
    found = check_sources.entries((ROOT / "monograph" / "monograph.tex").read_text(encoding="utf-8"))
    assert len(found) > 500
    assert sum(len(e["arxiv"]) for e in found) > 50
    assert sum(len(e["doi"]) for e in found) > 200
