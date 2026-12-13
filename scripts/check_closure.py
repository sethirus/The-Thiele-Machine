"""Read the live obligations. Only a reviewed, successful replay can discharge one."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile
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


# Read statement environments independently of the printed ledger. In particular,
# an uncatalogued theorem must remain visible even if nobody gives it a ledger ID.
STATEMENT = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|conjecture|claim|definition|example|remark|assumption|thesis)\}(.*?)\\end\{\1\}", re.S
)


def statements(path: str, text: str) -> dict[str, Obligation]:
    blocks = {}
    for match in STATEMENT.finditer(text):
        kind, body = match.groups()
        label = re.search(r"\\label\{([^}]+)\}", body)
        title = re.match(r"\s*\[([^\]]+)\]", body)
        if label:
            name = label[1]
        elif title:
            name = re.sub("[^a-z0-9]+", "-", title[1].lower()).strip("-")
        elif kind == "remark":
            anchors = re.findall(r"\\label\{([^}]+)\}", text[:match.start()])
            name = "remark-after-" + (anchors[-1] if anchors else "start")
        else:
            name = kind
        key = f"X:{Path(path).stem}:{name}"
        if key in blocks:
            raise ValueError(f"Duplicate statement ID {key}. Give each statement its own label")
        if not body.strip():
            raise ValueError(f"Empty statement {key}")
        # Examples and unclassified remarks can contain mathematical claims.
        # Explicit scope/credit notes still need evidence. Any "shown" clause
        # in a mixed statement takes precedence over its other classifications.
        tag = re.search(r"\\kind\{([^}]*)", body)
        proof = kind not in ("definition", "thesis", "assumption")
        if kind == "remark" and tag and re.match(r"(belief|thesis|cited|assumed)\b", tag[1]):
            proof = False
        if tag and re.search(r"\b(shown|proved here)\b", tag[1]):
            proof = True
        blocks[key] = Obligation("Proof" if proof else "Evidence", path, match[0])
    return blocks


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
        track = "Proof" if re.search(r"\b(shown|proved here)\b", cells[3], re.I) else "Evidence"
        items[key] = Obligation(track, MAP, line)
    for folder in ("monograph", "research/papers"):
        for source in sorted((root / folder).glob("*.tex")):
            path = source.relative_to(root).as_posix()
            blocks = statements(path, source.read_text(encoding="utf-8"))
            if items.keys() & blocks.keys():
                raise ValueError(f"Statement ID collision in {path}")
            items.update(blocks)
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
INVENTORY_DIGEST = "afa051c896dd17e5741d4c47ed044184bb278b28ec02a19d94653ea168d62f00"


@dataclass(frozen=True)
class Review:
    scope_digest: str
    files: dict[str, str]
    replay: Callable[[Path], str]
    requires: tuple[str, ...] = ()


def replay_settlement(root: Path) -> str:
    result = subprocess.run(["sh", SETTLE], cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines().count("Closed under the global context") != 24:
        raise ValueError("Expected all 24 closed settlement results")
    print(result.stdout.splitlines()[-1])
    return "REPLAY"


LEVERS = "monograph/checks/ch21_levers_general.v"


def replay_levers(root: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="lever-proof-") as tmp:
        source = Path(tmp) / Path(LEVERS).name
        source.write_bytes((root / LEVERS).read_bytes())
        result = subprocess.run(["coqc", source.name], cwd=tmp, check=True,
                                stdout=subprocess.PIPE, text=True)
        lines = result.stdout.splitlines()
        closed = "Closed under the global context"
        if ("Axioms:" in result.stdout or lines.count(closed) != 9
                or lines[-2:] != [closed, closed]
                or not {"SwapBox.swap_box", "swap_horizon"} <= set(lines)):
            raise ValueError("Expected both lever bounds and nine closed assumption reports")
        subprocess.run(["coqchk", "-silent", source.stem], cwd=tmp, check=True)
    return "LEVERS"


def replay_lever_claim(root: Path) -> str:
    # The general proof must already have passed in this same invocation.
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_book_ledger.py", "tests/test_lever_swap.py"],
                   cwd=root, check=True)
    return "L-93a"


LEVER_STATEMENT = "X:thiele_machine_math_spec:spec:levers-general"


def replay_lever_statement(root: Path) -> str:
    # Apply the lower bound to the proposed closed table itself. A mismatch
    # between the two models (or a missing premise) must fail type checking.
    witness = r"""
From Coq Require Import List Arith.
Require Import ch21_levers_general.
Import SwapBox.
Theorem attains_bound : forall T, 1 <= T ->
  length (places T) = 3*T+2 /\
  forall cover : list label,
    (forall p, reach label (left T) (right T) Z a b T p -> In p cover) ->
    length (places T) <= length cover.
Proof.
  intros T H.
  destruct (swap_box T H) as
    [_ [size [_ [_ [_ [rz [ra [rb [gg [ne [fb [_ [comm [rf [rg inj]]]]]]]]]]]]]]].
  split; [exact size|]. rewrite size.
  apply (swap_horizon label (left T) (right T) digit rf rg Z a b rz ra rb T H);
    auto.
  - intros i j p q I J P Q. exact (proj1 (inj i j p q I J P Q)).
  - intros i j p q I J P Q. exact (proj2 (inj i j p q I J P Q)).
Qed.
Print Assumptions attains_bound.
"""
    with tempfile.TemporaryDirectory(prefix="lever-fit-") as tmp:
        source = Path(tmp) / Path(LEVERS).name
        source.write_bytes((root / LEVERS).read_bytes())
        (Path(tmp) / "Fit.v").write_text(witness)
        subprocess.run(["coqc", source.name], cwd=tmp, check=True, stdout=subprocess.PIPE, text=True)
        output = subprocess.run(["coqc", "Fit.v"], cwd=tmp, check=True,
                                stdout=subprocess.PIPE, text=True).stdout
        if output.strip() != "Closed under the global context":
            raise ValueError("Lever bound and box failed to match without assumptions")
    return LEVER_STATEMENT


BUTTON_STATEMENT = "X:thiele_machine_math_spec:spec:same-bill"


def replay_button(root: Path) -> str:
    checked = subprocess.run(["sh", "research/frame/check.sh"], cwd=root, check=True,
                             stdout=subprocess.PIPE, text=True)
    if checked.stdout.splitlines() != ["Closed under the global context"] * 2:
        raise ValueError("Both largest_pile and same_readings_different_room must be closed")
    return BUTTON_STATEMENT


def replay_button_claim(root: Path) -> str:
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_book_ledger.py", "tests/test_repeated_close.py"],
                   cwd=root, check=True)
    return "L-92a"


# Read all three publication diffs before refreshing these pins.
WRITTEN = {
    BOOK: "6dac1c35384d7c16d139a33e34908b3363607ed530d646f22af6f503bee33c7c",
    SPEC: "258f0d3514a2468fcb8e342750a2e2ec7e075d7abc411b9fa1dab2cc1805a5aa",
    MAP: "50ea9a3121d60198313a8306da0567429fa798c493b20ad2549106c416094aaa",
}

LEVER_EVIDENCE = {
    **WRITTEN,
    LEVERS: "bcf2933d1be73f16759a1c7c6f24aa19587a28bc988abdd20dbb7e4d6a975577",
}


BUTTON_EVIDENCE = {
    **WRITTEN,
    "research/frame/RepeatedClose.v": "f1d64ab07ab65adce4204fcc1003f60cdbba0a47c7115d17fbd8a92a5d2da7bb",
    "research/frame/check.sh": "be661860301abde4c3c0ed5a0903896e8e7cf5cc812768cfd9802a81622f605d",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
}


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
    BUTTON_STATEMENT: Review(
        "bba7deaca9eca9b03b270292bcae6651ce3cf604f637fbc658cc1700ffbf5d60",
        BUTTON_EVIDENCE,
        replay_button,
    ),
    "L-92a": Review(
        "86e9dcb9106b7ad11f3186360acb1c1d40abd1433b8dcea23501327ca1790247",
        {
            **BUTTON_EVIDENCE,
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "tests/test_repeated_close.py": "9c5649e5ecd32a419c75bb375293b305b8fffd829caa2c04b12a06f618b9a999",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        replay_button_claim,
        requires=(BUTTON_STATEMENT,),
    ),
    "LEVERS": Review(
        "92bb25ba2375e088a639cfe1c751042c9c5ca9637fb50d824215023241d00afa",
        LEVER_EVIDENCE,
        replay_levers,
    ),
    LEVER_STATEMENT: Review(
        "cf0a6c1f9d6d5e41fff861fa5587f300a53aaac84deca65adca3504c533d479b",
        LEVER_EVIDENCE,
        replay_lever_statement,
        requires=("LEVERS",),
    ),
    "L-93a": Review(
        "5fb1ed0add7f6589993977a9608e2b7229b9ef29c8aea462f088c4fe549d4705",
        {
            **LEVER_EVIDENCE,
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "tests/test_lever_swap.py": "da1d3df2d2099fa59766bed7a9071e4e90d608698b8e00e4478838c6354b97bb",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        replay_lever_claim,
        requires=("LEVERS", LEVER_STATEMENT),
    ),
}


def validate(root: Path, items: dict[str, Obligation], reviews: dict[str, Review]) -> None:
    if not items or inventory_digest(items) != INVENTORY_DIGEST:
        raise ValueError("Inventory changed. Inspect the register and ledger diff for lost or narrowed work")
    validated = set()
    for key, review in reviews.items():
        if not validated.issuperset(review.requires):
            raise ValueError(f"{key}: prerequisite missing or out of order")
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
        validated.add(key)


def print_register(items: dict[str, Obligation], reviews: dict[str, Review]) -> None:
    """Generate a readable snapshot from the validated inventory, with no editable flags."""
    print("# The Thiele Machine · completion register\n")
    print(f"{len(items)} obligations. {len(items) - len(reviews)} awaiting review. "
          "This inventory does not replay the evidence or certify completion.\n")
    for name, prefix in (("Work programme", ""), ("Claim ledger", "L-"),
                         ("Statements in the editions", "X:")):
        print(f"## {name}\n")
        for key, item in items.items():
            if (prefix and not key.startswith(prefix)) or (not prefix and key.startswith(("L-", "X:"))):
                continue
            review = reviews.get(key)
            status = "Registered for replay" if review else "Awaiting review"
            print(f"### {key} · {item.track} · {status}\n")
            print(f"[{item.source}]({item.source})\n")
            if review and review.requires:
                print("Depends on " + ", ".join(review.requires) + "\n")
            if prefix:
                # Preserve all qualifiers, LaTeX and proof-map columns verbatim.
                print("    " + item.scope.replace("\n", "\n    ") + "\n")
            else:
                print(item.scope + "\n")


def check(root: Path, reviews: dict[str, Review], mode: str) -> int:
    items = inventory(root)
    validate(root, items, reviews)
    if mode == "markdown":
        print_register(items, reviews)
        return 0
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
    # A long verification can overlap an edit. Never certify stale inputs.
    validate(root, inventory(root), reviews)
    if pending:
        print("OPEN. Remaining obligations block completion.")
    else:
        print("Local replays passed. Check full CI and review this exact revision.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("status", "replay", "require", "markdown"), default="require")
    parser.add_argument("--show", metavar="ID", help="Inspect one obligation without issuing a verdict")
    args = parser.parse_args()
    try:
        if args.show:
            items = inventory(ROOT)
            validate(ROOT, items, REVIEWS)
            if args.show not in items:
                raise ValueError(f"Unknown obligation {args.show}")
            item = items[args.show]
            print(args.show, item.track, item.source, sep="  ")
            print(item.scope)
            print("Registered for replay" if args.show in REVIEWS else "Awaiting review")
            return 0
        return check(ROOT, REVIEWS, args.mode)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        if isinstance(error, subprocess.CalledProcessError) and error.stdout:
            print(error.stdout, file=sys.stderr)
        print(f"Closure check failed: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
