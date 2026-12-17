"""Repeat the dated title and abstract search for the 91s comparison."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from scripts.check_source_archives import download

REPO = "guanqun-yang/ArxivDB"
REVISION = "c980950f9ecebf80cb972b8deb5954ed14b2e725"
FIRST = "2610.26228"
LAST = "2612.23689"
FILES = {
    "2610.2xxxx.jsonl": "854faaa1d9fa15001bf835dbff17093ab8fd85505e026d36bc5054073972a5e5",
    "2610.3xxxx.jsonl": "d07d0a4c77491ab391d6f7eecd40eb2cc253d7814f5545473c0691ea645db77a",
    "2610.4xxxx.jsonl": "e433dbaee1b11240daa4149cdca2c7bf43b8839b5e398df2f8199ecb3ef6bb8e",
    "2611.0xxxx.jsonl": "4c36e7b112d35c286958502eeaaaad1b8e7108e938840fdb5f3fb82e981a94c6",
    "2611.1xxxx.jsonl": "586efd71e7abf29d5ef58a2275980609dec7a4b03bea87a833bd1b7da7657c27",
    "2611.2xxxx.jsonl": "b2855484878bdde966d6b33db49554f67c5f686371411fdbd3073d07f1bbcece",
    "2611.3xxxx.jsonl": "02eb1dfa029d2fc35d9f4acabd4ad032ff4e4d37747fecb8db9650a96c457216",
    "2611.4xxxx.jsonl": "36f61a5d41a3513c003e9fa7b8b792fa4a335ef83d6e6cd8517956401247cc20",
    "2612.0xxxx.jsonl": "16765b3ec5afe587554ab1d7dcbc1d0716e02278d03bf29891d588cf0e8af9fd",
    "2612.1xxxx.jsonl": "0c616f38209ee71b0395023b5749a512c0ea8e3de56deb617ca63bdf26a2598d",
    "2612.2xxxx.jsonl": "1d0adc98ace45bdf8b9815d39ac21674fe8088c4ef28d751b51380e95092f331",
}
EXPECTED = set("""
2610.26228 2610.30457 2610.34055 2610.34430 2610.37116
2611.03891 2611.07187 2611.08948 2611.09434 2611.10351
2611.15298 2611.17522 2611.17843 2611.17913 2611.21552
2611.22192 2611.24013 2611.26215 2611.26762 2611.27486
2611.35726 2611.38598 2612.06309 2612.10173 2612.15267
2612.16542 2612.17507 2612.17508 2612.18596
""".split())


def related(title, abstract):
    text = " ".join((title + " " + abstract).lower().split())
    if any(x in text for x in (FIRST, "fresh qubit", "noisy quantum reservoir")):
        return True
    if "quantum" not in text:
        return False
    return ("memory depth" in text
            or ("reservoir" in text and any(
                x in text for x in ("memory", "capacity", "depolariz", "echo state", "depth")))
            or ("depolariz" in text and ("echo state" in text or "fading memory" in text)))


def scan(cache, fetch=False):
    seen, hits = set(), {}
    for file, digest in FILES.items():
        path = cache / file
        if fetch and not path.exists():
            download(REPO, REVISION, "data/2026/" + file, path)
        data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Archive file differs: {file}")
        for line in data.splitlines():
            row = json.loads(line)
            key = row["id"]
            if key < FIRST:
                continue
            if key in seen or not key.startswith(file[:6]):
                raise ValueError(f"Repeated or misplaced identifier: {key}")
            seen.add(key)
            if related(row["title"], row["abstract"]):
                hits[key] = row
    if len(seen) != 81526 or max(seen) != LAST or set(hits) != EXPECTED:
        raise ValueError("Archive coverage or selected records changed")
    return hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--abstracts", action="store_true")
    args = parser.parse_args()
    for key, item in sorted(scan(args.cache, args.fetch).items()):
        print(key, item["title"])
        if args.abstracts:
            print(item["abstract"])
