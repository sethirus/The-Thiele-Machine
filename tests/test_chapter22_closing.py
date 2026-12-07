"""Chapter twenty-two's ledger rows are closed, or listed here as not yet closed.

A row is closed when its whole claim is proved in Coq and its kind says shown,
or when it is someone else's theorem and says cited, or when it is a choice and
says chosen.  The rows below are the ones that are not closed yet: part of the
claim is argued on the page, or computed, or proved for some sizes only.

The list may only shrink.  When a row is closed, take it off the list in the
same change.  A row that is not on the list must be shown, cited or chosen, and
a shown row must name the theorems that prove it.  The list ends empty.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "monograph" / "checks" / "proof_map.md"

# The rows that were not closed when this test was written.  Nothing may be added.
AT_THE_START = frozenset({"T12", "T15", "T16", "T20", "T22", "T23", "T25", "T26", "T27", "T30"})

# The rows not closed now, with what is missing from each.
NOT_YET_CLOSED = {
    "T12": "the game on the transform's graph and the transform modulo a prime are searched, not proved",
    "T15": "the numbers are worked out from the recipe by a program, not by Coq",
    "T16": "the count for the wraparound transform is argued, not proved in Coq",
    "T20": "the square table, the plays at exactly 2N - S ticks, the fold and the triangle's floor are not in Coq",
    "T22": "the numbers come from a search Coq has not checked",
    "T23": "the butterfly in floats is argued and counted, not proved in Coq",
    "T25": "Coq stops at height 133 and uses 4 where the claim says 3.29",
    "T26": "the cost of the last penny is argued and rests on a searched base case",
    "T27": "the tree's wall at the fastest pace is argued, and its numbers are searched",
    "T30": "the mixing machine's clock is searched for two, three and four registers, and open beyond",
}


def chapter22_rows() -> dict[str, dict[str, str]]:
    rows = {}
    for line in MAP.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| T"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 7 or cells[1] != "22":
            continue
        rows[cells[0]] = dict(zip(["id", "ch", "claim", "kind", "python", "gallina", "status"], cells))
    return rows


def test_the_list_only_shrinks() -> None:
    extra = sorted(set(NOT_YET_CLOSED) - AT_THE_START)
    assert not extra, f"rows added to the list of rows not yet closed: {extra}"


def test_every_listed_row_is_a_row_of_the_chapter() -> None:
    rows = chapter22_rows()
    assert len(rows) >= 30, "chapter twenty-two's rows not found in the proof map"
    missing = sorted(set(NOT_YET_CLOSED) - set(rows))
    assert not missing, f"listed rows that are not rows of chapter twenty-two: {missing}"


def test_every_other_row_is_shown_cited_or_chosen() -> None:
    bad = []
    for row_id, row in sorted(chapter22_rows().items()):
        if row_id in NOT_YET_CLOSED:
            continue
        kind = row["kind"].lower()
        if not kind.startswith(("shown", "cited", "chosen")):
            bad.append(f"{row_id}: kind is neither shown, cited nor chosen: {row['kind'][:60]}")
        elif kind.startswith("shown") and not re.search(r"\([^()]*\.v\)", row["gallina"]):
            bad.append(f"{row_id}: shown, but names no theorem")
    assert not bad, "\n".join(bad)
