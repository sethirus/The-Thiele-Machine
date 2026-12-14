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

from pathlib import Path

import pytest

from scripts.check_ch22_layers import FIVE_REPLAY_SECONDS, verify
from scripts.check_closure import inventory

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "monograph" / "checks" / "proof_map.md"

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


def test_no_ledger_exceptions() -> None:
    for row in chapter22_rows().values():
        assert not row["status"].startswith("[Open ledger row]"), row["id"]


def test_register_covers_all_chapter_rows_including_suffixes() -> None:
    rows = chapter22_rows()
    assert len(rows) >= 30, "chapter twenty-two's rows not found in the proof map"
    registered = {key[2:] for key in inventory(ROOT) if key.startswith("L-T")}
    assert registered == set(rows)


def test_every_row_is_shown_cited_or_chosen() -> None:
    bad = []
    for row_id, row in sorted(chapter22_rows().items()):
        kind = row["kind"].lower()
        if not kind.startswith(("shown", "cited", "chosen")):
            bad.append(f"{row_id}: kind is neither shown, cited nor chosen: {row['kind'][:60]}")
        elif kind.startswith("shown") and not re.search(r"\([^()]*\.v\)", row["gallina"]):
            bad.append(f"{row_id}: shown, but names no theorem")
    assert not bad, "\n".join(bad)


@pytest.mark.coq
@pytest.mark.parametrize("game", [
    "four",
    pytest.param("five", marks=pytest.mark.per_test_timeout(FIVE_REPLAY_SECONDS + 15 * 60)),
    pytest.param("tree", marks=pytest.mark.per_test_timeout(15 * 60)),
])
def test_distance_certificate_is_accepted(game: str) -> None:
    # Run in this process so a pytest timeout unwinds subprocess.run, reaps
    # the compiler and removes the temporary tree. Killing an intermediate
    # Python process used to leave a multi-GB compiler running for hours.
    # Allow the first compilation and cleanup time outside the replay budget.
    if not shutil.which("coqc") or (game != "five" and not shutil.which("ocamlopt")):
        pytest.skip("requires Coq and the native OCaml compiler")
    verify(game)


@pytest.mark.per_test_timeout(240)
@pytest.mark.parametrize("options", [["--marks", "1"], ["--marks", "2"], ["--residue"]])
def test_last_penny_stem_certificate(options):
    native = ["--coq"] if shutil.which("coqc") and shutil.which("ocamlopt") else []
    subprocess.run([sys.executable, str(ROOT / "scripts" / "check_ch22_stem.py"), *options, *native],
                   cwd=ROOT, check=True, timeout=225)


@pytest.mark.parametrize("change", ["missing", "extra", "assumption", "other"])
def test_five_rejects_incomplete_or_unexpected_reports(monkeypatch, change):
    closed = "Closed under the global context\n"
    invalid = {"missing": closed*2, "extra": closed*4,
               "assumption": closed*2 + "Axioms:\n" + closed,
               "other": closed*3 + "Unverified result\n"}
    calls = []

    def compile_source(command, **options):
        assert options["check"] is True
        calls.append(command[-1])
        if command[-1] == "plain_five_replay.v":
            assert options["timeout"] == FIVE_REPLAY_SECONDS
        return subprocess.CompletedProcess(command, 0, stdout=invalid[change])

    monkeypatch.setattr(subprocess, "run", compile_source)
    with pytest.raises(SystemExit, match="kernel replay"):
        verify("five")
    assert calls == ["ch22_mixexact.v", "plain_five_replay.v"]
