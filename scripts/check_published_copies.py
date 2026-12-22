#!/usr/bin/env python3
"""Check that the committed publications match a fresh build of their sources.

Run after ``monograph/build_monograph.sh``. The build overwrites the five PDFs
and all three text editions in the working tree, so the committed copies are read
from Git (``HEAD`` by default) and compared with the fresh ones.

Different TeX Live releases space letters and order figure labels differently,
so the comparison is per page on the multiset of non-space characters: a
changed, added or removed word fails, a moved kerning pair does not.

Checked for every publication:
  * the committed PDF has the fresh build's page count;
  * each page carries the same characters as the fresh page;
  * its metadata names the author and a title;
  * its opening pages name the source version from ``.zenodo.json``.
Checked for each text edition: it carries, page by page, the characters of the
committed PDF it was extracted from.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUTHOR = "Devon Thiele"
PUBLICATIONS = (
    "monograph/monograph.pdf",
    "monograph/workings.pdf",
    "monograph/thiele_machine_math_spec.pdf",
    "research/papers/sealed_dephasing.pdf",
    "research/papers/room_time_erasure.pdf",
)
TEXT_EDITIONS = {
    "monograph/monograph.txt": "monograph/monograph.pdf",
    "monograph/workings.txt": "monograph/workings.pdf",
    "monograph/math_spec_plaintext.txt": "monograph/thiele_machine_math_spec.pdf",
}
OPENING_PAGES = 5


def _run(*args: str) -> str:
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def _committed(rev: str, path: str, directory: Path) -> Path:
    data = subprocess.run(["git", "-C", str(ROOT), "show", f"{rev}:{path}"],
                          check=True, capture_output=True).stdout
    out = directory / path.replace("/", "__")
    out.write_bytes(data)
    return out


def _pages(text: str) -> list[Counter]:
    pages = text.split("\f")
    if pages and not pages[-1].strip():
        pages.pop()
    return [Counter(re.sub(r"\s", "", page)) for page in pages]


def _pdf_pages(pdf: Path) -> list[Counter]:
    return _pages(_run("pdftotext", "-layout", str(pdf), "-"))


def _info(pdf: Path) -> dict[str, str]:
    fields = {}
    for line in _run("pdfinfo", str(pdf)).splitlines():
        key, _, value = line.partition(":")
        fields[key.strip()] = value.strip()
    return fields


def _page_differences(expected: list[Counter], actual: list[Counter]) -> list[int]:
    return [n for n, (a, b) in enumerate(zip(expected, actual), 1) if a != b]


def check(rev: str) -> list[str]:
    version = json.loads((ROOT / ".zenodo.json").read_text(encoding="utf-8"))["version"]
    problems: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        committed_pdfs = {}
        for path in PUBLICATIONS:
            fresh = ROOT / path
            if not fresh.is_file():
                problems.append(f"{path}: no fresh build; run monograph/build_monograph.sh first")
                continue
            old = committed_pdfs[path] = _committed(rev, path, work)
            info = _info(old)
            if info.get("Author") != AUTHOR:
                problems.append(f"{path}: metadata author is {info.get('Author')!r}, not {AUTHOR!r}")
            if not info.get("Title"):
                problems.append(f"{path}: metadata has no title")
            opening = _run("pdftotext", "-l", str(OPENING_PAGES), str(old), "-")
            if not re.search(rf"source version {re.escape(version)}(?![.0-9])", " ".join(opening.lower().split())):
                problems.append(f"{path}: opening pages do not name source version {version}")

            expected, actual = _pdf_pages(fresh), _pdf_pages(old)
            if len(expected) != len(actual):
                problems.append(f"{path}: committed copy has {len(actual)} pages, "
                                f"the sources build {len(expected)}")
            stale = _page_differences(expected, actual)
            if stale:
                shown = ", ".join(map(str, stale[:20])) + (" ..." if len(stale) > 20 else "")
                problems.append(f"{path}: committed copy differs from the sources on pages {shown}")

        for text_path, pdf_path in TEXT_EDITIONS.items():
            if pdf_path not in committed_pdfs:
                continue
            text = _committed(rev, text_path, work).read_text(encoding="utf-8")
            expected, actual = _pdf_pages(committed_pdfs[pdf_path]), _pages(text)
            if len(expected) != len(actual):
                problems.append(f"{text_path}: {len(actual)} pages, {pdf_path} has {len(expected)}")
            stale = _page_differences(expected, actual)
            if stale:
                shown = ", ".join(map(str, stale[:20])) + (" ..." if len(stale) > 20 else "")
                problems.append(f"{text_path}: differs from {pdf_path} on pages {shown}")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--rev", default="HEAD", help="Git revision holding the committed copies")
    args = parser.parse_args()
    problems = check(args.rev)
    for problem in problems:
        print(f"[published-copies] FAIL: {problem}", file=sys.stderr)
    if problems:
        print("[published-copies] Rebuild with monograph/build_monograph.sh and commit the results.",
              file=sys.stderr)
        return 1
    print(f"[published-copies] OK: {len(PUBLICATIONS)} publications and "
          f"{len(TEXT_EDITIONS)} text editions match their sources.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
