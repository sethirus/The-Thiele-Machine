"""Check that the editorial decisions still address the fixed reading copy."""
import csv
import subprocess
from collections import Counter
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent
BASELINE = "0cff0a61f391d6200d3b2c6305b6426f1da09616"


def check_revised_lines():
    editions = {}
    seen = set()
    with (DIRECTORY / "revised-lines.tsv").open(newline="") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            edition = row["edition_text_blob"]
            if edition not in editions:
                content = subprocess.check_output(
                    ["git", "cat-file", "blob", edition], cwd=DIRECTORY, encoding="utf-8"
                )
                editions[edition] = [
                    [line.strip() for line in page.splitlines() if line.strip()]
                    for page in content.split("\f")
                ]
            page, line = int(row["page"]), int(row["line"])
            key = (edition, page, line)
            if page < 1 or line < 1 or key in seen or not row["reading"].strip():
                raise ValueError(f"Invalid revised reading at {key}")
            if editions[edition][page - 1][line - 1] != row["printed"]:
                raise ValueError(f"Revised line differs at {key}")
            seen.add(key)
    return len(seen)


def check_visuals(page_count):
    statuses = {}
    keys = set()
    observations = {}
    with (DIRECTORY / "visual-audit.tsv").open(newline="") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            page = int(row["page"])
            key = (page, row["element"])
            if not row["element"].strip() or key in keys:
                raise ValueError(f"Missing or duplicate visual element at {key}")
            keys.add(key)
            status = row["status"]
            note = row["observation"].strip()
            if status not in {"pending", "inspected"} or bool(note) != (status == "inspected"):
                raise ValueError(f"Visual reading and status disagree at {key}")
            if page in statuses and status != statuses[page]:
                raise ValueError(f"Page {page} appears both inspected and pending")
            statuses[page] = status
            if note:
                if note in observations:
                    raise ValueError(f"Same visual observation at {observations[note]} and {key}")
                observations[note] = key
    if set(statuses) != set(range(1, page_count + 1)):
        raise ValueError("Visual inventory does not cover the entire reading copy")
    return sum(status == "inspected" for status in statuses.values())


def main():
    original = subprocess.check_output(
        ["git", "show", f"{BASELINE}:monograph/monograph.txt"],
        cwd=DIRECTORY,
        encoding="utf-8",
    )
    expected = []
    for page, block in enumerate(original.split("\f"), 1):
        lines = (line.strip() for line in block.splitlines() if line.strip())
        expected.extend((str(page), str(i), line) for i, line in enumerate(lines, 1))

    counts = Counter()
    first_pending = None
    with (DIRECTORY / "line-audit.tsv").open(newline="") as file:
        rows = csv.DictReader(file, delimiter="\t")
        for row, anchor in zip(rows, expected, strict=True):
            key = (row["page"], row["line"], row["original"])
            if key != anchor:
                raise ValueError(f"Original line differs at {anchor[:2]}")
            decision = row["decision"]
            if decision not in {"pending", "retain", "revise", "remove"}:
                raise ValueError(f"Unknown decision at {key[:2]}")
            if bool(row["reading"]) != (decision != "pending"):
                raise ValueError(f"Reading note and decision disagree at {key[:2]}")
            if bool(row["revision"]) != (decision in {"revise", "remove"}):
                raise ValueError(f"Revision note and decision disagree at {key[:2]}")
            if decision == "pending" and first_pending is None:
                first_pending = key[:2]
            counts[decision] += 1
    total = counts.total()
    print(f"{total - counts['pending']:,} of {total:,} original lines have decisions.")
    for key in ("retain", "revise", "remove", "pending"):
        print(f"{key:>8}  {counts[key]:,}")
    page_count = len(original.removesuffix("\f").split("\f"))
    print(f"{check_visuals(page_count):,} of {page_count:,} original pages have visual observations.")
    print(f"{check_revised_lines():,} typeset rereadings are recorded across the cited editions.")
    if first_pending:
        page, line = first_pending
        print(f"Next original line awaiting a decision: page {page}, line {line}.")


if __name__ == "__main__":
    main()
