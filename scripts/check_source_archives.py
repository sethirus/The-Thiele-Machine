"""Cross-check source identities when the primary registry cannot be reached.

Run python -m scripts.check_source_archives with --cache DIR and --fetch
to populate missing files from the two recorded GitHub revisions via gh.
Without --fetch the check reads only cached data. Do not infer a quotation,
publication priority or a theorem statement from an index entry.
"""
import argparse
import base64
import csv
import hashlib
import io
import json
import re
import subprocess
import zipfile
from pathlib import Path

from scripts.check_sources import BOOK, entries, norm

OLD = ("staeiou/arxiv_archive", "f043eb1d71da6ed2fb9eac63ab8707359ff606ea")
NEW = ("guanqun-yang/ArxivDB", "c980950f9ecebf80cb972b8deb5954ed14b2e725")
REPORT = BOOK.parents[1] / "research/papers/archive-records.json"
EXTRA = {"math/0606047", "1506.04885", "2104.13073", "0801.3306", "2109.04976"}


def location(number):
    digits = number.split("/")[-1]
    yy = int(digits[:2])
    year = 1900 + yy if yy >= 91 else 2000 + yy
    if year < 2011:
        return OLD, f"processed_data/20200101/per_year/{year}.tsv.zip"
    return NEW, f"data/{year}/{digits[:-4]}xxxx.jsonl"


def old_number(value):
    # The annual TSV treated the decimal form as a number. Between
    # 2007 and 2010 both halves always have four digits.
    if re.fullmatch(r"[0-9]{3,4}\.[0-9]{1,4}", value):
        a, b = value.split(".")
        return a.zfill(4) + "." + b.ljust(4, "0")
    return value


def download(repo, revision, name, path):
    ident = subprocess.check_output(
        ["gh", "api", f"repos/{repo}/contents/{name}?ref={revision}", "--jq", ".sha"],
        text=True).strip()
    data = base64.b64decode(subprocess.check_output(
        ["gh", "api", f"repos/{repo}/git/blobs/{ident}", "--jq", ".content"]))
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != ident:
        raise ValueError(f"Incomplete download of {name}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def records(path, name, wanted):
    if name.endswith(".zip"):
        with zipfile.ZipFile(path) as archive, archive.open(name[:-4]) as src:
            for r in csv.DictReader(io.TextIOWrapper(src, encoding="utf8"), delimiter="\t"):
                key = old_number(r["arxiv_id"])
                if key in wanted:
                    yield key, r["title"], r["author_text"], r["abstract"]
    else:
        with path.open(encoding="utf8") as src:
            for line in src:
                r = json.loads(line)
                if r["id"] in wanted:
                    yield r["id"], r["title"], ", ".join(r["authors"]), r["abstract"]


def digest(x):
    return hashlib.sha256(x.encode("utf8")).hexdigest()


def snapshot(cache, fetch):
    refs = {}
    for e in entries(BOOK.read_text()):
        for key in e["arxiv"]:
            if key in refs:
                raise ValueError(f"Multiple entries for {key}")
            refs[key] = e
    batches = {}
    for key in sorted(refs.keys() | EXTRA):
        batches.setdefault(location(key), set()).add(key)
    found = {}
    for ((repo, rev), name), keys in batches.items():
        path = cache / Path(name).name
        if fetch and not path.exists():
            download(repo, rev, name, path)
        for key, title, authors, abstract in records(path, name, keys):
            if key in found or not (title and authors and abstract):
                raise ValueError(f"Duplicate or incomplete record for {key}")
            entry = refs.get(key)
            found[key] = {
                "title": title,
                "authors_sha256": digest(authors),
                "abstract_sha256": digest(abstract),
                "entry_sha256": digest(entry["plain"]) if entry else None,
                "title_in_entry": norm(title) in norm(entry["plain"]) if entry else None,
            }
        if keys - found.keys():
            raise ValueError(f"Unresolved entries in {name}: {sorted(keys-found.keys())}")
    return found


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    seen = snapshot(args.cache, args.fetch)
    baseline = json.loads(REPORT.read_text())
    drift = sorted(i for i in seen.keys() | baseline.keys() if seen.get(i) != baseline.get(i))
    if drift:
        raise SystemExit("Review changed records " + ", ".join(drift))
    cited = [v for v in seen.values() if v["entry_sha256"]]
    print(f"Recovered {len(cited)} source records and {len(seen)-len(cited)} comparison records.")
    print("Title variants or indirect references", sorted(
        i for i, v in seen.items() if v["title_in_entry"] is False))
