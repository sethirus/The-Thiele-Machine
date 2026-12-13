"""Check the Chapter 22 ledger rows against the project’s Tier 1 proof queue.

The index owns the outstanding work and its exit criteria. This gate covers
the remaining ledger rows and the register and tree distance certificates.
The chapter's open sharpenings have separate entries in the same queue.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys

import pytest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "monograph" / "checks" / "proof_map.md"

INDEX = ROOT / "PROJECT_INDEX.md"
# Rows still eligible for a ledger exception after the clock and tree certificates.
OPEN_EXCEPTIONS: frozenset[str] = frozenset()


def open_ledger_rows() -> set[str]:
    section = INDEX.read_text(encoding="utf-8").split("### Chapter 22 ledger rows\n", 1)[1]
    section = section.split("\n#", 1)[0]
    return set(re.findall(r"^\| (T[0-9]+) \|", section, re.MULTILINE))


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
    extra = sorted(open_ledger_rows() - OPEN_EXCEPTIONS)
    assert not extra, f"rows added to the list of rows not yet closed: {extra}"


def test_every_listed_row_is_a_row_of_the_chapter() -> None:
    rows = chapter22_rows()
    assert len(rows) >= 30, "chapter twenty-two's rows not found in the proof map"
    marked_open = {row_id for row_id, row in rows.items()
                   if row["status"].startswith("[Open ledger row](../../PROJECT_INDEX.md#tier-1)")}
    assert open_ledger_rows() == marked_open, "Tier 1 and the proof map disagree on open Chapter 22 rows"


def test_every_other_row_is_shown_cited_or_chosen() -> None:
    bad = []
    open_rows = open_ledger_rows()
    for row_id, row in sorted(chapter22_rows().items()):
        if row_id in open_rows:
            continue
        kind = row["kind"].lower()
        if not kind.startswith(("shown", "cited", "chosen")):
            bad.append(f"{row_id}: kind is neither shown, cited nor chosen: {row['kind'][:60]}")
        elif kind.startswith("shown") and not re.search(r"\([^()]*\.v\)", row["gallina"]):
            bad.append(f"{row_id}: shown, but names no theorem")
    assert not bad, "\n".join(bad)


@pytest.mark.coq
@pytest.mark.parametrize("game", ["four", pytest.param("five", marks=pytest.mark.per_test_timeout(3660)), "tree"])
def test_distance_certificate_is_accepted(game: str) -> None:
    # The five-register layers are rebuilt inside the Coq kernel (about 40 minutes, 5.5 GB); no OCaml.
    if not shutil.which("coqc") or (game != "five" and not shutil.which("ocamlopt")):
        pytest.skip("requires Coq and the native OCaml compiler")
    subprocess.run([sys.executable, str(ROOT / "scripts" / "check_ch22_layers.py"), game],
                   cwd=ROOT, check=True, timeout=3600 if game == "five" else 900)


@pytest.mark.per_test_timeout(240)
@pytest.mark.parametrize("options", [["--marks", "1"], ["--marks", "2"], ["--residue"]])
def test_last_penny_stem_certificate(options):
    native = ["--coq"] if shutil.which("coqc") and shutil.which("ocamlopt") else []
    subprocess.run([sys.executable, str(ROOT / "scripts" / "check_ch22_stem.py"), *options, *native],
                   cwd=ROOT, check=True, timeout=225)
