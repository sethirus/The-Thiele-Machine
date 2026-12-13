"""Read the live obligations. Only a reviewed, successful replay can discharge one."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import partial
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
INVENTORY_DIGEST = "dc04f9726c1e432345b5973d84789fab9e2b532c1ef63d2fcab9b69df9bd99fd"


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


BUDGET = "X:thiele_machine_math_spec:spec:room-budget"
RESERVE = "X:thiele_machine_math_spec:spec:last-layer"
PAPER_RESERVE = "X:sealed_dephasing:last-layer"
LEAN = "monograph/checks/lean"


def check_real_assumptions(output: str) -> None:
    # Standard Coq reals use these principles. Completeness uses sig_not_dec too.
    real = {"ClassicalDedekindReals.sig_forall_dec",
            "FunctionalExtensionality.functional_extensionality_dep"}
    expected = [real, real | {"ClassicalDedekindReals.sig_not_dec"}, real]
    blocks = output.split("Axioms:\n")
    if blocks[0] or len(blocks) != 4:
        raise ValueError("Missing assumption report for a room proof")
    for block, allowed in zip(blocks[1:], expected):
        names = {line.split()[0].rstrip(":") for line in block.splitlines()
                 if line and not line[0].isspace()}
        if names != allowed:
            raise ValueError(f"Unexpected dependencies in the room proof: {names}")


def replay_budget(root: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="room-proof-") as tmp:
        source = Path(tmp) / "RoomBudget.v"
        source.write_bytes((root / "research/frame/RoomBudget.v").read_bytes())
        output = subprocess.run(["coqc", "-q", source.name], cwd=tmp, check=True,
                                text=True, stdout=subprocess.PIPE).stdout
        check_real_assumptions(output)
        subprocess.run(["coqchk", "-silent", source.stem], cwd=tmp, check=True)
    # Re-elaborate the actual sources with guarded axiom reports, even on a cache hit.
    subprocess.run(["lake", "env", "lean", "ThieleBook/RoomBudget.lean"],
                   cwd=root / LEAN, check=True)
    return BUDGET


def replay_reserve(root: Path) -> str:
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run(["lake", "env", "lean", "ThieleBook/LastLayer.lean"],
                   cwd=root / LEAN, check=True)
    return RESERVE


def room_cases(root: Path, *nodes: str) -> None:
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends",
                    "--require-passes", *nodes], check=True, cwd=root)


def replay_allowance_claim(root: Path) -> str:
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_room_budget.py::test_every_signed_three_stop_road_map")
    return "L-92b"


def replay_reserve_claim(root: Path) -> str:
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_room_budget.py::test_terminal_reserve_even_when_the_decoder_discards_everything")
    return "L-92c"


def replay_paper_reserve(root: Path) -> str:
    room_cases(root, "tests/test_room_budget.py::test_integer_certificates_for_printed_ceilings")
    return PAPER_RESERVE


def replay_frame(root: Path) -> str:
    # Both the fixed-button proof and the conditional channel theorem have run.
    room_cases(root, "tests/test_repeated_close.py", "tests/test_room_budget.py")
    return "FRAME"


READINGS = "monograph/checks/ch23_what_a_run_computes"
INTERFACE = "research/frame/Observations.v"
SETTLES = "X:thiele_machine_math_spec:spec:settles"
LATE = "X:thiele_machine_math_spec:spec:late-look"


def replay_readings(root: Path, key: str) -> str:
    """Rebuild the source and query every declaration in the reviewed claim."""
    if key == SETTLES:
        names = ["what_is_kept_stays_kept", "kept_is_what_every_later_look_agrees_on",
                 "what_is_kept_grows_exactly_where_there_is_no_way_back",
                 "a_run_settles_something_exactly_when_there_is_no_way_back",
                 "any_record_that_stays_rises_only_where_there_is_no_way_back",
                 "a_record_that_stays_is_made_of_kept_questions",
                 "it_is_a_thiele_machine_exactly_when", "at_no_price_it_keeps_every_line_but_the_toll"]
    elif key == LATE:
        names = ["a_late_look_can_rely_on_it_exactly_when_it_is_kept",
                 "with_one_rule_a_run_computes_something_exactly_when_its_start_never_comes_back",
                 "with_no_two_arrows_meeting_the_machine_comes_back_to_its_start_again_and_again",
                 "with_no_two_arrows_meeting_there_is_always_a_way_back",
                 "with_no_two_arrows_meeting_nothing_is_settled",
                 "a_move_with_no_way_back_lands_two_on_one"]
    else:
        row = inventory(root)[key].scope.split("|")[6].strip()
        name_text, source = row.split(" (")
        if source != "checks/ch23_what_a_run_computes.v)":
            raise ValueError(f"{key} needs a different proof replay")
        names = [s.strip() for s in name_text.split(",")]
        if key == "L-117e":
            names.extend(["same_gains", "stream_agreement", "parity_alone_is_insufficient"])
        elif key == "L-117f":
            names.extend(["saved_flip", "zero_prefix_is_open"])
    if not names or not all(re.fullmatch(r"[a-z_]+", n) for n in names):
        raise ValueError(f"Missing or invalid proof names for {key}")
    with tempfile.TemporaryDirectory(prefix="readings-") as tmp:
        for file, reports in [(READINGS + ".v", 34), (INTERFACE, 6)]:
            src = Path(tmp) / Path(file).name
            src.write_bytes((root / file).read_bytes())
            out = subprocess.run(["coqc", "-q", src.name], cwd=tmp, check=True,
                                 text=True, stdout=subprocess.PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * reports:
                raise ValueError(f"Unexpected assumptions in {file}")
        probe = Path(tmp) / "Review.v"
        probe.write_text("Require Import ch23_what_a_run_computes Observations.\n"
                         "Import DeclaredInterface.\n" +
                         "".join(f"Print Assumptions {name}.\n" for name in names))
        out = subprocess.run(["coqc", "-q", probe.name], cwd=tmp, check=True,
                             text=True, stdout=subprocess.PIPE).stdout
        if out.splitlines() != ["Closed under the global context"] * len(names):
            raise ValueError(f"{key} has unverified assumptions")
        subprocess.run(["coqchk", "-silent", "Observations", "Review"], cwd=tmp, check=True)
    if key == SETTLES:
        result = subprocess.run([sys.executable, READINGS + ".py"], cwd=root, check=True,
                                text=True, stdout=subprocess.PIPE)
        if result.stdout.splitlines() != [
            "machines: 69695 | stopping machines: 10552 | printing machines: 768 | guessing machines: 4330",
            "failures: 0 []",
        ]:
            raise ValueError("The finite trial cross-check failed or changed scope")
    return key


CUT = "X:cut_and_observation:a-cut-carrying-the-point-s-edge"
INHERIT = "X:cut_and_observation:inherited-machine-on-a-side"
OUTSIDE = "X:cut_and_observation:kept-questions-forced-on-the-outside"
ORIGIN = "X:cut_and_observation:finding-the-original-point-without-a-clock"


def replay_cut(root: Path, key: str) -> str:
    statements = {
        CUT: "Cut.side_member_iff_place Cut.both_sides",
        INHERIT: "InheritedCut.erase_rejections InheritedCut.inherited_membership",
        OUTSIDE: ("CoupledOutside.outside_inj CoupledOutside.hole CoupledOutside.kept "
                  "CoupledOutside.nested CoupledOutside.exact_layer CoupledOutside.distinct_ticks"),
        ORIGIN: "OpenOrigin.prefix_shut OpenOrigin.open_origin_is_unique scan_recovers_origin",
    }
    if key in statements:
        names = statements[key].split()
    else:
        names = [s.strip() for s in inventory(root)[key].scope.split("|")[6].split("(")[0].split(",")]
    if not names or not all(re.fullmatch(r"[a-zA-Z_.]+", n) for n in names):
        raise ValueError(f"Missing or invalid proof names for {key}")
    origin = key in {ORIGIN, "L-117g"}
    stem = "ch00_two_sides" if origin else "ch00_the_point"
    imports = ("OpenOrigin" if origin else
               "Cut RelativePoint InheritedCut CoupledOutside CoupledInside SettledRegion FiniteSettledOutside")
    with tempfile.TemporaryDirectory(prefix="point-") as tmp:
        src = Path(tmp) / (stem + ".v")
        src.write_bytes((root / "monograph/checks" / src.name).read_bytes())
        probe = Path(tmp) / "Review.v"
        probe.write_text(f"Require Import {stem}.\nImport {imports}.\n" +
                         "".join(f"Print Assumptions {name}.\n" for name in names))
        for path, count in [(src, 28 if origin else 43), (probe, len(names))]:
            out = subprocess.run(["coqc", "-q", path.name], cwd=tmp, check=True,
                                 text=True, stdout=subprocess.PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions for {key}")
        # All other reviews require the kernel replay for the identical source.
        if key in {CUT, ORIGIN}:
            subprocess.run(["coqchk", "-silent", stem], cwd=tmp, check=True)
    return key


# Read all three publication diffs before refreshing these pins.
WRITTEN = {
    BOOK: "bc9b23bb79c0a3d9d6bd9cc92e11a24277667f2f919c314bada93d397a16f110",
    SPEC: "d8e1f6905a6f5deb185cd01728428fccfddbc38e187f42ceadd85421376dc4d5",
    MAP: "02b4357866022507a3eb3b508fe6829428bc4e3fd53f446b42730eb1e01c9177",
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


ROOM_EVIDENCE = {
    **BUTTON_EVIDENCE,
    "research/frame/RoomBudget.v": "e30bf4eb68c72ebf042c5c02da07c96ad9fdc4f5862667efdedc1204a4c7dd43",
    "tests/test_room_budget.py": "f6f7ce4ec8f60717667d849ec7bf71e803bbb7268e886fc3fd2f491a4a6d1f81",
    "tests/test_repeated_close.py": "9c5649e5ecd32a419c75bb375293b305b8fffd829caa2c04b12a06f618b9a999",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "monograph/figs/ch21-room.tex": "bec0c2cd006a5d8963e2c84196d9b6f2bfbd976d17a34bf04f00a2680df77fd4",
    "research/papers/sealed_dephasing.tex": "579ae73a2738501f4f6242d8ad944d880091fe435aad3e3f3e6681e77d815bb8",
    "monograph/checks/lean/lakefile.toml": "a4bf8da17d2a68aded91c526f864899f95afe8174a6fb213aa6548ec60142d41",
    "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
    "monograph/checks/lean/quantumInfo-ci.patch": "faaa6939295efabf8d832892d439a212a90aebc470d989f84a42c59966f6dd06",
    "monograph/checks/lean/ThieleBook/RoomBudget.lean": "6890de886bda346cbd0d19684542a1230a183d311aa79d2a5f87eb17c20aad57",
    "monograph/checks/lean/ThieleBook/LastLayer.lean": "800eea60c9e7672ccf480aecfa3cbf0fe7e4e1309776e4f0e85050f33caac84f",
    "monograph/checks/lean/ThieleBook/TickBudget.lean": "2076bae3541df0e47de3f685f99f178de9bbbdaf22a651b1b7d43a4c9b7ba5e9",
    "monograph/checks/lean/ThieleBook/SealedMemory.lean": "591b148c380a32de61db4090506acedf271721a670fac6b9ac90df40690ecf60",
    "monograph/checks/lean/ThieleBook/QuantumMemory.lean": "361665670b0ef5e2130162dbc9fedb4504039d3a70b24b5741ac3f95c7af72ad",
    "monograph/checks/lean/ThieleBook/MemoryReadings.lean": "3b6d7052c755379058a72eb400c9c004e580a6f5f7aaa9a4f41ca8e788ef4405",
    "monograph/checks/lean/ThieleBook/MemoryPinching.lean": "f53f306cc8ff5540928cf6784d8c091d2e8f927060d2e41ce9b2b1bf35935329",
    "monograph/checks/lean/ThieleBook/MatrixReadings.lean": "0f34da68dc19b46d403a1e6c8e5c73082b6b419e048d4faf6d3d92b505d50ce5",
    "monograph/checks/lean/ThieleBook/MemoryChannels.lean": "7491cf2b3f81fbf3096da2d046d4cc833c53ba349a5e37948038948abca742e7",
    "monograph/checks/lean/ThieleBook/PhaseKraus.lean": "d358b936caafe4c78455363915fe9f486cf3da5e030d938b8d9cb4cc466a2f7c",
}


READING_EVIDENCE = {
    **WRITTEN,
    "monograph/permitted_readings.tex": "10d9d9e182156f62fc86881d6b19774f2423ed1d2eef0604614302f152269aa8",
    "monograph/checks/ch23_what_a_run_computes.v": "f02dc7cee1506a18bcc95308f19ddb36db1a32a829a372000b51f102a7f5de93",
    "monograph/checks/ch23_what_a_run_computes.py": "893216b283f16cdd8a4fc7cdac64f78eab1c7566b93fd4098bcb8392ebdcb788",
    "research/frame/Observations.v": "6f5bbd3f08c8598f1c8aa93e56ccabdc9c24257516bfd0fef7bb57deb456297b",
}


CUT_EVIDENCE = {
    **WRITTEN,
    "monograph/cut_and_observation.tex": "177740e90735dd942e43b676325570de19bf18c55d3726ab7e27a9f4fd026307",
    "monograph/point_and_room.tex": "b84f3c422e49846863092b08c0ddcdfdff54e05ea176d27cf0846510f177daf4",
    "monograph/surrounding_levels.tex": "5af73705a5b3dc87cab948c06fe7b3d34e199168dc3ea626016e7aa0fe5ba7ac",
    "monograph/checks/ch00_the_point.v": "7a55cf185da03d9a2c31a33f79ee52b340258ae1fd15f12bd1c0ec6e8245d317",
    "monograph/checks/ch00_two_sides.v": "860d48299ee0ce9e8e10eb5548a83de32a3e2abdf6d56b3fb7b43292d187577a",
    "monograph/figs/room-at-closing.tex": "2faef81ff593da9190a631f41cc77e9a010020bad0683ebcfa6c076fe8eefa1b",
    "monograph/figs/two-shut-faces.tex": "2c95f84d8bd1fc4ec1b3ffeb28aaba710585288b078362a5d01d1227f86bb160",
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
    BUDGET: Review(
        "f8ba533ac82d427a12e641f8385349f5fd870ba257cfa10c7706f1c809261bec",
        ROOM_EVIDENCE,
        replay_budget,
    ),
    "L-92b": Review(
        "9154104b93b3dbbbaaed9b3fd8583c53293e2651effdc7b8187b37d6a13f3faa",
        ROOM_EVIDENCE,
        replay_allowance_claim,
        requires=(BUDGET,),
    ),
    RESERVE: Review(
        "99928f9e00b3809a661117ea134644c83383a5508a984efc03b2e9e8bdccc9e4",
        ROOM_EVIDENCE,
        replay_reserve,
        requires=(BUDGET,),
    ),
    "L-92c": Review(
        "a72f9ee10f05a5fb32021eaef5ddcccf9eee917439bf13c3808ec07a3dfc085e",
        ROOM_EVIDENCE,
        replay_reserve_claim,
        requires=(RESERVE,),
    ),
    PAPER_RESERVE: Review(
        "ee3064a6b90c6f6a7dbf5982d524c56925df1401011b340c831871e6c0ebc3a6",
        ROOM_EVIDENCE,
        replay_paper_reserve,
        requires=(RESERVE, "L-92c"),
    ),
    "FRAME": Review(
        "355915ba7bf614332282992866914da6ba9bd27bf66f41edbd63fbef0e81c8e3",
        ROOM_EVIDENCE,
        replay_frame,
        requires=("L-92a", "L-92b", "L-92c", PAPER_RESERVE),
    ),
    SETTLES: Review(
        "2b6717457396dc3637adce202d08fdfbb45f7a8f472364236d3b7f6e0fcf98e7",
        READING_EVIDENCE,
        partial(replay_readings, key=SETTLES),
    ),
    LATE: Review(
        "ac3ad42f3b7f6171139e83023d55f5e7fb9e86e8242d6288876026460caa64ed",
        READING_EVIDENCE,
        partial(replay_readings, key=LATE),
        requires=(SETTLES,),
    ),
    "L-110f": Review(
        "2d37d108912d71e55ce47fa83d682ee95b0f234e6fc7a320100faf81532c337d",
        READING_EVIDENCE,
        partial(replay_readings, key="L-110f"),
        requires=(SETTLES, LATE),
    ),
    "L-110g": Review(
        "3b30b805df1d951c1d72d2b8041c7cfeec523135c493c98be7a022d8e14698c5",
        READING_EVIDENCE,
        partial(replay_readings, key="L-110g"),
        requires=(SETTLES, LATE),
    ),
    "L-110h": Review(
        "122b582a63c087597bb68dd9f081697697f76aabb1551bf4ad912a83512d22e1",
        READING_EVIDENCE,
        partial(replay_readings, key="L-110h"),
        requires=(SETTLES,),
    ),
    "L-117e": Review(
        "73380d28ec2948af3b64e6e1e37d49e8b8329d73905e887da44826cf43fdb70b",
        READING_EVIDENCE,
        partial(replay_readings, key="L-117e"),
    ),
    "L-117f": Review(
        "5c6d13d2adfec1adc4be1e5145bf26a68d4092efae4d5c33ef4595591da2e88a",
        READING_EVIDENCE,
        partial(replay_readings, key="L-117f"),
        requires=("L-117e",),
    ),
    CUT: Review(
        "7d4447ffefb0e92bcf2ed48c84bd18ea3c0a0f1e484ef5cc0a14bb1fd8d8a3fb",
        CUT_EVIDENCE,
        partial(replay_cut, key=CUT),
    ),
    INHERIT: Review(
        "5026c359c3da5e22ab3d84986701071627b8da7a69da994a8b54654cc9e44692",
        CUT_EVIDENCE,
        partial(replay_cut, key=INHERIT),
        requires=(CUT,),
    ),
    OUTSIDE: Review(
        "394e30d79b777ae17031e0f7e0ea1fedbcd63a395d9d436e765821e59bdab768",
        CUT_EVIDENCE,
        partial(replay_cut, key=OUTSIDE),
        requires=(CUT,),
    ),
    ORIGIN: Review(
        "d161744b8a8b63b47df5ac4f0347eea02122b65be734a38d0777fd9f430a6564",
        CUT_EVIDENCE,
        partial(replay_cut, key=ORIGIN),
    ),
    "L-117a": Review(
        "22ee7793856e574a073d28caebbb04ca1c3c08fde69a7862d2d0df19e7cdc2db",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117a"),
        requires=(CUT,),
    ),
    "L-117b": Review(
        "ef7e2c9f32edf703a07bd15cd190eaf07f4aaae222a7ce2000599305429fe8f2",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117b"),
        requires=(INHERIT,),
    ),
    "L-117c": Review(
        "d1ed1c7f575f7b49e53d6829229f2268dfb9dd2aa18518dc224a9ffba52743eb",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117c"),
        requires=(CUT,),
    ),
    "L-117d": Review(
        "316ec58d3b542f668a302a1623bf414891024a12268f4e8c07efde4c3b4c04b7",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117d"),
        requires=(CUT,),
    ),
    "L-117g": Review(
        "050a2b8a53fd1274876b1e47f28a67a1356bd0c1fb0de37beabf8f84fb9fc65c",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117g"),
        requires=(ORIGIN,),
    ),
    "L-117h": Review(
        "8015199fcb17fd955b83018a5b616a9a79246de505e45a7e5cf2fc863f779f93",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117h"),
        requires=(OUTSIDE,),
    ),
    "L-117i": Review(
        "220e4be884b649dcf3981de4915fb61faef5f79ad6cf97723d7a1094269fe925",
        CUT_EVIDENCE,
        partial(replay_cut, key="L-117i"),
        requires=(OUTSIDE,),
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
