"""Read the live obligations. Only a reviewed, successful replay can discharge one."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from typing import Callable

ROOT = Path(__file__).resolve().parents[1]
INDEX = "PROJECT_INDEX.md"
MAP = "monograph/checks/proof_map.md"
BOOK = "monograph/monograph.tex"
SPEC = "monograph/thiele_machine_math_spec.tex"
SETTLE = "research/uncomputation/decomposition/check_coq.sh"


@dataclass(frozen=True)
class Obligation:
    track: str
    source: str
    scope: str


def inventory(root: Path) -> dict[str, Obligation]:
    index = (root / INDEX).read_text(encoding="utf-8")
    if re.search(r"tier 1 is empty", index, re.I):
        raise ValueError("Completion is computed, never declared in the index")
    _, block = index.split("<!-- obligations:start -->")
    table, _ = block.split("<!-- obligations:end -->")
    rows = table.strip().splitlines()
    if rows[:2] != ["| ID | Track | Start here | Exact exit condition |", "|---|---|---|---|"]:
        raise ValueError("Missing completion table header")

    items = {}
    for row in rows[2:]:
        match = re.fullmatch(
            r"\| ([A-Z][A-Z0-9-]*) \| (Proof|Delivery|Evidence) \| "
            r"\[[^\]]+\]\(([\w./-]+)\) \| ([^|]+) \|", row
        )
        if not match:
            raise ValueError(f"Malformed obligation: {row}")
        key, track, source, scope = match.groups()
        if key in items or key.startswith("L-") or not scope.strip():
            raise ValueError(f"Duplicate, reserved or empty obligation: {key}")
        if not (root / source).is_file() or root not in (root / source).resolve().parents:
            raise ValueError(f"{key}: missing or external source {source}")
        items[key] = Obligation(track, source, scope)

    for line in (root / MAP).read_text(encoding="utf-8").splitlines():
        if not line.startswith("|") or line.startswith(("| #", "|---")):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) != 7 or not re.fullmatch(r"[A-Za-z0-9]+", cells[0]):
            raise ValueError(f"Malformed proof-map entry: {line[:100]}")
        key = "L-" + cells[0]
        if key in items or not cells[2] or not cells[3]:
            raise ValueError(f"Duplicate or empty ledger entry: {key}")
        track = "Proof" if re.search(r"\bshown\b", cells[3], re.I) else "Evidence"
        items[key] = Obligation(track, MAP, line)
    return items


def digest(text: str) -> str:
    return sha256(text.encode("utf-8")).hexdigest()


def inventory_digest(items: dict[str, Obligation]) -> str:
    # Pin all requirements, including the printed claim and its full kind.
    # Updates to the evidence columns only invalidate the affected review.
    lines = []
    for key, item in sorted(items.items()):
        scope = item.scope if item.source != MAP else "|".join(item.scope.split("|")[2:5])
        lines.append(f"{key} {item.track} {item.source} {scope}")
    return digest("\n".join(lines))


# Review inventory additions explicitly. Never rebaseline to remove an obligation.
INVENTORY_DIGEST = "c43f17038acdef6706e9ab81590e64e61d2b1c75c95bd50648bedf17a270e171"


@dataclass(frozen=True)
class Review:
    scope_digest: str
    files: dict[str, str]
    replay: Callable[[Path], str]


def replay_settlement(root: Path) -> str:
    result = subprocess.run(["sh", SETTLE], cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines().count("Closed under the global context") != 24:
        raise ValueError("Expected all 24 closed settlement results")
    print(result.stdout.splitlines()[-1])
    return "REPLAY"


# Register a dedicated verifier with the reviewed content, never a status bit.
REVIEWS = {
    "REPLAY": Review(
        "e2fcfa43eca388472d9eda2dbb092cb51c7dde5d014ccd3b524f17f4e5072c3f",
        {
            SETTLE: "79fc01a7f7b51ec2456e8ad8157a57f9480dcedb30fde2cbd5d3ac15ed122064",
            "research/uncomputation/decomposition/ch22_settle.v": "9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f",
            "monograph/checks/ch22_toll.v": "a101225ce05e3a58e2158dbb04dc356d5a072aae707a9d14a80404923cb8eaa3",
        },
        replay_settlement,
    ),
}


def validate(root: Path, items: dict[str, Obligation], reviews: dict[str, Review]) -> None:
    if not items or inventory_digest(items) != INVENTORY_DIGEST:
        raise ValueError("Inventory changed. Inspect the register and ledger diff for lost or narrowed work")
    for key, review in reviews.items():
        if key not in items or review.scope_digest != digest(items[key].scope):
            raise ValueError(f"{key}: scope changed or missing")
        target = items[key]
        if target.source not in review.files:
            raise ValueError(f"{key}: missing primary evidence")
        if target.track == "Proof":
            if not {BOOK, SPEC, MAP}.issubset(review.files):
                raise ValueError(f"{key}: need both written proofs and the proof map")
            if not any(path.endswith((".v", ".lean")) for path in review.files):
                raise ValueError(f"{key}: missing formal evidence")
        for name, expected in review.files.items():
            path = (root / name).resolve()
            if root not in path.parents or not path.is_file() or not path.stat().st_size:
                raise ValueError(f"{key}: invalid evidence {name}")
            if sha256(path.read_bytes()).hexdigest() != expected:
                raise ValueError(f"{key}: evidence changed, review {name} again")


def check(root: Path, reviews: dict[str, Review], mode: str) -> int:
    items = inventory(root)
    validate(root, items, reviews)
    pending = [key for key in items if key not in reviews]
    for track in ("Proof", "Evidence", "Delivery"):
        keys = [key for key in pending if items[key].track == track]
        print(f"{track} still awaiting review ({len(keys)}):", " ".join(keys))
    print(f"{len(items)} obligations, {len(pending)} without reviews. Registered for replay:",
          " ".join(reviews) or "none", flush=True)
    if mode == "status":
        print("Inventory only. No replays performed.")
        return 0
    if mode == "require" and pending:
        print("OPEN. Final sign-off refused before replay.", file=sys.stderr)
        return 1
    for key, review in reviews.items():
        print(f"Replaying {key}", flush=True)
        if review.replay(root) != key:
            raise ValueError(f"{key}: verifier did not confirm this obligation")
    if pending:
        print("OPEN. Remaining obligations block completion.")
    else:
        print("Local replays passed. Check full CI and review this exact revision.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("status", "replay", "require"), default="require")
    args = parser.parse_args()
    try:
        return check(ROOT, REVIEWS, args.mode)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        if isinstance(error, subprocess.CalledProcessError) and error.stdout:
            print(error.stdout, file=sys.stderr)
        print(f"Closure check failed: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
