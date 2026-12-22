"""Check the record of the Sources list (SOURCES) against the book.

Every entry of the book's Sources list must have one record in records.json, matched by the
SHA-256 of the entry's text. A record says whether the work was read in a free copy (`read`),
read by one of the repository's own source reviews (`review`), or could not be read (`unread`),
and gives a verdict for each claim the book makes about the work: in the entry itself or in a
sentence of the book, named by its coverage key.

Exit status 0 only when every entry has a record, every named sentence still exists, and every
claim is settled: `supported` by a passage of a copy that was read, or `attribution-only`, a plain
statement of who did what, confirmed by an abstract or a free secondary source the record names.
An unread work may carry only attribution-only claims. Any other verdict lists the claim and
exits with status 2.

Every sentence outside the Sources list that names the first author of an entry (by surname)
must be tied to a record of an entry with that first author, or be listed in mentions.json with
the reason it is not a claim about that work. Editing such a sentence changes its key, so it has
to be checked again.

Every entry in the Sources list of the companion volume, Workings, must be a copy of an entry
in the book's list, so the book's record covers it.

With --online every copy is fetched again and its SHA-256 compared with the record.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BOOK = ROOT / "monograph/monograph.tex"
# The companion volume repeats the book's entries for the sources its two parts cite.
WORKINGS = ROOT / "monograph/workings.tex"
SETTLED = {"supported", "attribution-only"}
STATUSES = {"read", "review", "unread"}


def entries(volume=BOOK):
    lines = volume.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("\\section*{Sources}"))
    return [line for line in lines[start:] if line.startswith("\\noindent")]


def digest(entry):
    return sha256(" ".join(entry.split()).encode()).hexdigest()


_CACHE = {}


def all_sentences(with_lines=False):
    """Every sentence of the book, as (unit, key, text), keyed the way scripts/coverage.py keys them.

    With with_lines, each tuple also carries the file and line where its paragraph starts."""
    stamp = max(f.stat().st_mtime_ns for f in BOOK.parent.glob("*.tex"))
    if _CACHE.get("stamp") == stamp and with_lines in _CACHE:
        return list(_CACHE[with_lines])
    sys.path.insert(0, str(ROOT))
    from scripts import coverage
    found, seen, paragraph, current, where = [], {}, [], None, None

    def flush():
        if not paragraph:
            return
        for sentence in re.split(r"(?<=[.!?])\s+", " ".join(paragraph)):
            sentence = coverage.normal(sentence)
            if len(sentence) <= 20:
                continue
            k = coverage.key(sentence)
            seen[(current, k)] = seen.get((current, k), 0) + 1
            n = seen[(current, k)]
            row = (current, k if n == 1 else f"{k}.{n}", sentence)
            found.append(row + where if with_lines else row)

    for unit, name, number, text in coverage.lines():
        if unit.startswith("notes/"):
            break
        if unit != current or not text.strip() or re.match(r"[A-Z]*[0-9]+[a-z]*\.\\enspace", text):
            flush()
            paragraph, current = [], unit
            if not text.strip():
                continue
        if not paragraph:
            where = (name, number)
        paragraph.append(text)
    flush()
    if _CACHE.get("stamp") != stamp:
        _CACHE.clear()
        _CACHE["stamp"] = stamp
    _CACHE[with_lines] = list(found)
    return found


SKIP = {"Inc", "Ltd", "Team", "Project", "Foundation", "Group", "Office", "Committee", "Agency",
        "Institute", "Ethereum", "Wikipedia", "Physics", "Mesures"}


def plain(text):
    return re.sub(r"\\['`\"^~]\{?(\w)\}?", r"\1", text).replace("{", "").replace("}", "")


def surname(entry):
    """The first author's surname, or None when the entry has no personal first author."""
    text = plain(re.sub(r"^\\noindent\s*", "", entry))
    text = re.sub(r"\s\((?:chair|ed\.|eds\.)\)|\s+et al\.|,? Jr\.", "", text)
    ends = [m.start() for m in (re.search(r"\s\((?:c\. |n\.d\.|[A-Z][a-z]+ )?\d{0,4}", text),
                                re.search(r"(?<=[a-z]{2})\.\s", text)) if m]
    authors = text[:min(ends)] if ends else text
    first = re.split(r",| and | \\& ", authors)[0].split()
    if not first:
        return None
    name = first[-1].strip(".")
    if len(name) < 2 or name in SKIP or not name[0].isupper():
        return None
    return name


def unmentioned(records, mentions, sentences=None):
    """Sentences naming an entry's first author that neither a record nor mentions.json covers."""
    lines = BOOK.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("\\section*{Sources}")) + 1
    names = {digest(e): surname(e) for e in entries()}
    placed = {}
    for record in records:
        for claim in record["claims"]:
            placed.setdefault(claim["where"], set()).add(names.get(record["entry_sha256"]))
    covered = {(m["surname"], m["where"]) for m in mentions}
    sentences = sentences or all_sentences(with_lines=True)
    body = [(f"{u}:{k}", plain(t)) for u, k, t, f, ln in sentences
            if not (f == "monograph.tex" and ln >= start) and u != "W-sources"]
    words = [(where, set(re.findall(r"\w+", text)), text) for where, text in body]
    missing = []
    for name in sorted({x for x in names.values() if x}):
        simple = re.fullmatch(r"\w+", name) is not None
        pattern = re.compile(r"\b" + re.escape(name) + r"\b")
        for where, tokens, text in words:
            hit = name in tokens if simple else bool(pattern.search(text))
            if hit and name not in placed.get(where, ()) and (name, where) not in covered:
                missing.append(f"{where} names {name} but no record or mention covers it")
    return missing


def sentence_keys():
    return {(unit, key) for unit, key, _ in all_sentences()}


def check(records, mentions=None):
    problems = []
    by_digest = {}
    for record in records:
        if record["entry_sha256"] in by_digest:
            problems.append(f"entry {record['work']}: two records")
        by_digest[record["entry_sha256"]] = record
    wanted = [digest(entry) for entry in entries()]
    for number, key in enumerate(wanted, 1):
        if key not in by_digest:
            problems.append(f"Sources entry {number}: no record (entry text changed or new)")
    for key in set(by_digest) - set(wanted):
        problems.append(f"record {by_digest[key]['work']}: entry no longer in the book")
    for number, entry in enumerate(entries(WORKINGS), 1):
        if digest(entry) not in wanted:
            problems.append(f"Workings Sources entry {number}: not a copy of an entry in the book")
    sentences = all_sentences(with_lines=True)
    keys = {(unit, key) for unit, key, *_ in sentences}
    for record in records:
        name = record["work"]
        if record["status"] not in STATUSES:
            problems.append(f"{name}: unknown status {record['status']}")
        if record["status"] == "read" and not (record.get("copy") or {}).get("sha256"):
            problems.append(f"{name}: read without a recorded copy")
        if not record["claims"]:
            problems.append(f"{name}: no claim recorded")
        for claim in record["claims"]:
            where = claim["where"]
            if where != "entry":
                unit, _, key = where.partition(":")
                if (unit, key) not in keys:
                    problems.append(f"{name}: sentence {where} is no longer in the book")
            verdict = claim["verdict"]
            if verdict not in SETTLED:
                problems.append(f"{name}: {where}: {verdict}: {claim['text'][:80]}")
            elif record["status"] == "unread" and verdict != "attribution-only":
                problems.append(f"{name}: unread work cannot support {where}")
            elif verdict == "supported" and not (claim.get("page") and claim.get("fragment")):
                problems.append(f"{name}: {where}: supported without page and fragment")
            elif verdict == "attribution-only" and not claim.get("basis"):
                problems.append(f"{name}: {where}: attribution without its basis")
    if mentions is not None:
        for m in mentions:
            if not m.get("basis"):
                problems.append(f"mention {m['where']} of {m['surname']}: no reason given")
            unit, _, key = m["where"].partition(":")
            if (unit, key) not in keys:
                problems.append(f"mention {m['where']} of {m['surname']}: sentence no longer in the book")
        problems += unmentioned(records, mentions, sentences)
    return problems


def online(records):
    problems = []
    for record in records:
        copy = record.get("copy") or {}
        if record["status"] != "read" or not copy.get("url"):
            continue
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "copy"
            done = subprocess.run(["curl", "-sSL", "--max-time", "120", "-o", str(target), copy["url"]],
                                  capture_output=True, text=True)
            if done.returncode or not target.exists():
                problems.append(f"{record['work']}: fetch failed: {done.stderr.strip()[:120]}")
            elif sha256(target.read_bytes()).hexdigest() != copy["sha256"]:
                problems.append(f"{record['work']}: the copy at {copy['url']} has changed")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args()
    records = json.loads((HERE / "records.json").read_text(encoding="utf-8"))
    mentions = json.loads((HERE / "mentions.json").read_text(encoding="utf-8"))
    problems = check(records, mentions)
    if args.online:
        problems += online(records)
    counts = {status: sum(r["status"] == status for r in records) for status in sorted(STATUSES)}
    print(f"{len(records)} records: " + ", ".join(f"{n} {s}" for s, n in counts.items()))
    if problems:
        print("\n".join(problems))
        return 2
    print("SOURCES")
    return 0


if __name__ == "__main__":
    sys.exit(main())
