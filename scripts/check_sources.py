"""Check the book's list of sources against the public registries.

Every entry in the Sources section that carries an arXiv number or a DOI is
looked up where that number is registered: arXiv's own index for the first,
doi.org for the second. The script then holds the registered title and the
registered authors against the entry in the book.

Three things can come out.

  not found      The number resolves to nothing. That is an error, and the
                 script exits with status 1.
  to look at     The registered title or first authors do not appear in the
                 entry. Most of these are honest: a reprint or a translation
                 registered under a later title, or an entry that says it knows
                 a paper only through another paper and links that one. Each
                 needs a person to read the entry.
  year           The registered year is more than a year from the entry's.
                 Reprints, translations and conference papers do this.

With --links it also asks every other web address in the Sources whether it
still answers. A site that refuses automated readers is listed apart from a
site that says the page is gone.

Nothing here says a source supports what the book takes from it. It says the
source exists and is the paper the entry names.

Run:  python scripts/check_sources.py
      python scripts/check_sources.py --links
      python scripts/check_sources.py --cache build/sources   (keep what was fetched)

It needs the network and the Python standard library.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from difflib import SequenceMatcher
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "monograph" / "monograph.tex"
AGENT = "reference-check/1.0"


def detex(text: str) -> str:
    """Plain words from a stretch of the book's LaTeX."""
    text = re.sub(r"\\href\{[^}]*\}\{([^}]*)\}", r"\1", text)
    text = re.sub(r"\\[`'^\"~=.uvHtcdbk]\s*\{?\\?([A-Za-z])\}?", r"\1", text)
    for command, plain in ((r"\ss", "ss"), (r"\o", "o"), (r"\O", "O"), (r"\l", "l"), (r"\L", "L"), (r"\ae", "ae"), (r"\i", "i")):
        text = text.replace(command, plain)
    text = re.sub(r"\\[a-zA-Z]+\*?", " ", text)
    return re.sub(r"[{}$~]", " ", text)


def norm(text: str) -> str:
    """Lower case, no accents, no markup, single spaces."""
    text = unicodedata.normalize("NFKD", text or "")
    text = "".join(ch for ch in text if not unicodedata.combining(ch))
    text = re.sub(r"<[^>]+>", " ", text)
    return re.sub(r"[^a-z0-9]+", " ", text.lower()).strip()


def entries(tex: str) -> list[dict]:
    """The entries of the Sources section, each with its numbers."""
    sources = tex[tex.index(r"\section*{Sources}"):]
    found = []
    for match in re.finditer(r"^\\noindent (.*?)(?=\n\n|\n\\noindent|\Z)", sources, re.S | re.M):
        raw = match.group(1)
        year = re.search(r"\((\d{4})[a-z]?(?:[,;/–-][^)]*)?\)\.", raw)
        arxiv = sorted({re.sub(r"v\d+$", "", a) for a in re.findall(r"arxiv\.org/abs/([A-Za-z\-.]*/?\d[\d.]*\d(?:v\d+)?)", raw)})
        dois = sorted({d.rstrip(".,;") for d in re.findall(r"doi\.org/(10\.[^}\s]+)", raw)})
        after = detex(raw[year.end():]) if year else detex(raw)
        title = re.split(r"(?<=[a-z0-9)\"'])[.?!]\s+(?=[A-Z\[`\"])", after.strip(), maxsplit=1)[0]
        found.append({
            "authors": detex(raw[:year.start()]).strip() if year else detex(raw)[:120],
            "year": int(year.group(1)) if year else None,
            "title": title.strip(),
            "plain": detex(raw),
            "arxiv": arxiv,
            "doi": dois,
            "links": [u for u in re.findall(r"\\href\{([^}]*)\}", raw) if u.startswith("http") and "doi.org/" not in u and "arxiv.org/abs/" not in u],
        })
    return found


def title_matches(registered: str, entry: dict) -> bool:
    """The registered title is in the entry, or close to the entry's title."""
    want = norm(registered)
    if not want:
        return True
    if want in norm(entry["plain"]):
        return True
    if SequenceMatcher(None, want, norm(entry["title"])).ratio() >= 0.8:
        return True
    long_words = [w for w in want.split() if len(w) > 3]
    here = norm(entry["plain"])
    return bool(long_words) and sum(w in here for w in long_words) / len(long_words) >= 0.85


def author_matches(registered: list[str], entry: dict) -> bool:
    """One of the first three registered authors is named in the entry."""
    if not registered:
        return True
    here = norm(entry["authors"] + " " + entry["plain"][:400])
    for name in registered[:3]:
        family = norm(name).split()[-1] if norm(name) else ""
        if family and family in here:
            return True
    return False


def fetch(url: str, headers: dict | None = None, tries: int = 3) -> tuple[object, bytes]:
    failure: object = None
    for attempt in range(tries):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": AGENT, **(headers or {})})
            with urllib.request.urlopen(request, timeout=40) as reply:
                return reply.status, reply.read()
        except urllib.error.HTTPError as error:
            if error.code in (404, 410):
                return error.code, b""
            failure = error.code
        except Exception as error:  # the network fails in many ways; report which
            failure = type(error).__name__
        time.sleep(2 + 3 * attempt)
    return failure, b""


def look_up_arxiv(numbers: list[str], known: dict) -> dict:
    atom = {"a": "http://www.w3.org/2005/Atom"}
    todo = [n for n in numbers if n not in known]
    for start in range(0, len(todo), 40):
        batch = todo[start:start + 40]
        status, body = fetch("https://export.arxiv.org/api/query?max_results=100&id_list=" + ",".join(batch))
        if status == 200:
            for item in ET.fromstring(body).findall("a:entry", atom):
                title = item.find("a:title", atom)
                if title is None or title.text is None:
                    continue
                number = re.sub(r"v\d+$", "", item.find("a:id", atom).text.rsplit("/abs/", 1)[-1])
                known[number] = {
                    "title": " ".join(title.text.split()),
                    "authors": [a.find("a:name", atom).text for a in item.findall("a:author", atom)],
                }
        for number in batch:
            known.setdefault(number, None)
        time.sleep(3.2)  # arXiv asks for three seconds between requests
    return known


def look_up_doi(doi: str) -> dict:
    status, body = fetch("https://doi.org/" + urllib.parse.quote(doi, safe="/()<>;:"), {"Accept": "application/vnd.citationstyles.csl+json"})
    if status != 200:
        return {"error": str(status)}
    try:
        record = json.loads(body)
    except ValueError:
        return {"error": "unreadable"}
    title = record.get("title")
    title = title[0] if isinstance(title, list) and title else title
    year = None
    for key in ("issued", "published-print", "published-online", "published", "created"):
        parts = (record.get(key) or {}).get("date-parts")
        if parts and parts[0] and parts[0][0]:
            year = parts[0][0]
            break
    return {
        "title": title or "",
        "authors": [(a.get("family") or a.get("literal") or a.get("name") or "") for a in record.get("author", [])],
        "year": year,
    }


def look_up_link(url: str) -> tuple[str, object]:
    address = url.replace("\\%", "%").replace("\\#", "#").replace("\\_", "_").replace("\\&", "&")
    answer: object = None
    for method in ("HEAD", "GET"):
        try:
            request = urllib.request.Request(address, method=method, headers={"User-Agent": "Mozilla/5.0 " + AGENT, "Accept": "*/*"})
            with urllib.request.urlopen(request, timeout=30) as reply:
                return url, reply.status
        except urllib.error.HTTPError as error:
            answer = error.code
            if error.code in (404, 410) and method == "GET":
                return url, error.code
        except Exception as error:  # the network fails in many ways; report which
            answer = type(error).__name__
    return url, answer


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--links", action="store_true", help="also ask every other web address whether it answers")
    parser.add_argument("--cache", type=Path, help="a folder to keep what was fetched, so a second run asks only for what is new")
    args = parser.parse_args()

    found = entries(BOOK.read_text(encoding="utf-8"))
    arxiv_numbers = sorted({n for e in found for n in e["arxiv"]})
    dois = sorted({d for e in found for d in e["doi"]})
    print(f"{len(found)} entries, {len(arxiv_numbers)} arXiv numbers, {len(dois)} DOIs")

    arxiv_known: dict = {}
    doi_known: dict = {}
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
        for name, store in (("arxiv.json", arxiv_known), ("doi.json", doi_known)):
            if (args.cache / name).exists():
                store.update(json.loads((args.cache / name).read_text()))
    look_up_arxiv(arxiv_numbers, arxiv_known)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        todo = [d for d in dois if d not in doi_known]
        for doi, record in zip(todo, pool.map(look_up_doi, todo)):
            doi_known[doi] = record
    if args.cache:
        (args.cache / "arxiv.json").write_text(json.dumps(arxiv_known, indent=1))
        (args.cache / "doi.json").write_text(json.dumps(doi_known, indent=1))

    not_found, to_look_at, years = [], [], []
    for entry in found:
        who = entry["authors"][:60]
        for number in entry["arxiv"]:
            record = arxiv_known.get(number)
            if not record:
                not_found.append(f"arXiv:{number}  ({who})")
            elif not title_matches(record["title"], entry) or not author_matches(record["authors"], entry):
                to_look_at.append(f"arXiv:{number}  registered as: {record['title'][:80]} / {', '.join(record['authors'][:3])}  ({who})")
        for doi in entry["doi"]:
            record = doi_known.get(doi) or {"error": "no answer"}
            if "error" in record:
                not_found.append(f"doi:{doi}  {record['error']}  ({who})")
                continue
            if not title_matches(record["title"], entry) or not author_matches(record["authors"], entry):
                to_look_at.append(f"doi:{doi}  registered as: {record['title'][:80]} / {', '.join(record['authors'][:3])}  ({who})")
            if record.get("year") and entry["year"] and abs(record["year"] - entry["year"]) > 1:
                years.append(f"doi:{doi}  registered {record['year']}, entry {entry['year']}  ({who})")

    for heading, lines in (("not found", not_found), ("to look at", to_look_at), ("year", years)):
        print(f"\n{heading}: {len(lines)}")
        for line in lines:
            print("  " + line)

    if args.links:
        links = sorted({u for e in found for u in e["links"]})
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            answers = dict(pool.map(look_up_link, links))
        gone = [u for u, a in answers.items() if a in (404, 410)]
        refused = [f"{a}  {u}" for u, a in answers.items() if a != 200 and a not in (404, 410)]
        print(f"\n{len(links)} other links, {sum(a == 200 for a in answers.values())} answer")
        print(f"\ngone: {len(gone)}")
        for url in gone:
            print("  " + url)
        print(f"\nrefused or unreachable from here: {len(refused)}")
        for line in refused:
            print("  " + line)
        if gone:
            return 1

    return 1 if not_found else 0


if __name__ == "__main__":
    sys.exit(main())
