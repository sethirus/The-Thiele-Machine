"""Read the live obligations. Only a reviewed, successful replay can discharge one."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
import os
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
# The companion volume holds the full working behind Chapters 21 and 22.
WORKINGS = "monograph/workings.tex"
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
    # Unnamed remarks inherit the last complete label in their prefix.
    # Reuse the scan as the prefix grows across a long edition.
    labels = re.finditer(r"\\label\{([^}]+)\}", text)
    pending = next(labels, None)
    anchor = "start"
    for match in STATEMENT.finditer(text):
        kind, body = match.groups()
        label = re.search(r"\\label\{([^}]+)\}", body)
        title = re.match(r"\s*\[([^\]]+)\]", body)
        if label:
            name = label[1]
        elif title:
            name = re.sub("[^a-z0-9]+", "-", title[1].lower()).strip("-")
        elif kind == "remark":
            while pending is not None and pending.end() <= match.start():
                anchor = pending[1]
                pending = next(labels, None)
            name = "remark-after-" + anchor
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
        track = "Proof" if re.search(r"\b(shown|proved here|draft proof)\b", cells[3], re.I) else "Evidence"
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
INVENTORY_DIGEST = "82510f40861297b01c142b01947d02743a2c121e13e3ead54c3939f8c4d2bbee"


# The owner can withdraw a named task. The row keeps its wording and stays
# in the table. Every withdrawal is pinned here, so one cannot be added or
# reworded without changing this line. Never withdraw a row to avoid a proof.
WITHDRAWN_DIGEST = "c177c0c79572c459c93c1c2aca9f1a3faf07fca8e94e15f9313597fa8ea8866f"


def withdrawn(root: Path, items: dict[str, Obligation]) -> dict[str, tuple[str, str, str]]:
    index = (root / INDEX).read_text(encoding="utf-8")
    if "<!-- withdrawn:start -->" not in index:
        raise ValueError("Missing withdrawal table")
    table = index.split("<!-- withdrawn:start -->")[1].split("<!-- withdrawn:end -->")[0].strip()
    rows = table.splitlines()
    if rows[:2] != ["| ID | Date | Commit | Reason |", "|---|---|---|---|"]:
        raise ValueError("Missing withdrawal table header")
    gone = {}
    for row in rows[2:]:
        match = re.fullmatch(
            r"\| ([A-Z][A-Z0-9-]*) \| (\d{4}-\d{2}-\d{2}) \| ([0-9a-f]{7,40}) \| ([^|]{60,}) \|", row)
        if not match:
            raise ValueError(f"Malformed withdrawal: {row}")
        key, date, commit, reason = match.groups()
        if key in gone or key not in items or items[key].source == MAP or key.startswith(("L-", "X:")):
            raise ValueError(f"Only a named task in the table can be withdrawn, once: {key}")
        gone[key] = (date, commit, reason.strip())
    if digest(table) != WITHDRAWN_DIGEST:
        raise ValueError("Withdrawals changed. Review each one and pin the table.")
    return gone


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


GRID = "X:thiele_machine_math_spec:spec:grid"
CERTIFICATION_SOURCE = "coq/kernel/nfi/UniversalCertificationCost.v"
GRID_SOURCES = (CERTIFICATION_SOURCE, "monograph/checks/ch21_grid.v", "minimal/CommutingGrid.v",
                "research/frame/GridFit.v")


def replay_grid(root: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="lamps-") as tmp:
        for name, expected in zip(GRID_SOURCES, (1, 1, 0, 8), strict=True):
            source = Path(tmp) / Path(name).name
            source.write_bytes((root / name).read_bytes())
            result = subprocess.run(["coqc", "-q", "-noglob", source.name], cwd=tmp,
                                    check=True, text=True, stdout=subprocess.PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise ValueError(f"Unexpected grid reports for {name}")
        subprocess.run(["coqchk", "-silent", "GridFit"], cwd=tmp, check=True)
    room_cases(root, "tests/test_grid_places.py")
    return GRID


def replay_grid_row(root: Path) -> str:
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_keeping.py]")
    return "L-97"


IDLE_TRAILS = "X:thiele_machine_math_spec:spec:levers-idle"
FINITE_LEVERS = "X:thiele_machine_math_spec:spec:levers"
ENDLESS_LEVERS = "X:thiele_machine_math_spec:spec:levers-forever"


def replay_trails(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_levers.py"], cwd=root, check=True)
    room_cases(root, "tests/test_lever_trails.py::test_exact_report_count")
    return IDLE_TRAILS


def replay_lifetime(key: str, root: Path) -> str:
    # Both cases use the named paths and lower bounds checked in replay_trails.
    cases = "tests/test_lever_trails.py::test_lifetimes"
    if key in ("L-93", "L-98"):
        room_cases(root, "tests/test_book_ledger.py",
                   "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_keeping.py]")
    else:
        room_cases(root, cases)
    return key


def replay_levers(root: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="lever-proof-") as tmp:
        source = Path(tmp) / Path(LEVERS).name
        source.write_bytes((root / LEVERS).read_bytes())
        result = subprocess.run(["coqc", source.name], cwd=tmp, check=True,
                                stdout=subprocess.PIPE, text=True)
        lines = result.stdout.splitlines()
        closed = "Closed under the global context"
        if ("Axioms:" in result.stdout or lines.count(closed) != 11
                or lines[-2:] != [closed, closed]
                or not {"SwapBox.swap_box", "swap_horizon"} <= set(lines)):
            raise ValueError("Expected both lever bounds and eleven closed assumption reports")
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


RESET_PLACES = "X:thiele_machine_math_spec:spec:room"


def replay_places(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_seats.py"], cwd=root, check=True)
    room_cases(root, "tests/test_reset_places.py")
    return RESET_PLACES


def replay_reset_row(key: str, root: Path) -> str:
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_keeping.py]",
               "tests/test_reset_places.py")
    return key


BUTTON_STATEMENT = "X:thiele_machine_math_spec:spec:same-bill"


OUTSIDE_ROOM = "X:thiele_machine_math_spec:spec:button-room"


def replay_outside_room(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_button_room.py"], cwd=root, check=True)
    return OUTSIDE_ROOM


def replay_outside_claim(root: Path) -> str:
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_book_ledger.py", "tests/test_button_room.py"], cwd=root, check=True)
    return "L-92d"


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
PAPER_THRESHOLDS = "X:room_time_erasure:thm:thresholds"
PAPER_SITE = "X:sealed_dephasing:one"
PAPER_CLOCK = "X:sealed_dephasing:theorem"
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
        kernel = Path(tmp) / Path(CERTIFICATION_SOURCE).name
        kernel.write_bytes((root / CERTIFICATION_SOURCE).read_bytes())
        subprocess.run(["coqc", "-q", kernel.name], cwd=tmp, check=True, stdout=subprocess.PIPE)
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


def replay_compiler(root: Path) -> str:
    room_cases(root, "tests/test_compiler_replay.py",
               "tests/test_research_handoffs.py::test_live_reset_requires_the_classical_contract",
               "tests/test_research_handoffs.py::test_fixed_room_compilation_preserves_output_and_cleans_work",
               "tests/test_research_handoffs.py::test_qasm_rejects_aliased_gate_and_wrong_output")
    result = subprocess.run([sys.executable, "research/uncomputation/replay_compiler.py"],
                            cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["COMPILER"]:
        raise ValueError("missing compiler replay result")
    return "COMPILER"


FIVE_CLOCK = ("L-T30b", "X:thiele_machine_math_spec:spec:mixing-clock")


def replay_clean_overlap(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{overlap_clock.tex}") != 1:
            raise ValueError("Both editions must include the clean chain proof exactly once")
    run = subprocess.run([sys.executable, "research/frame/check_overlap.py"], cwd=root,
                         text=True, stdout=subprocess.PIPE, check=True)
    if run.stdout.splitlines() != [
        "Clean 16, five registers. Zero pairs 71, one pair 67, unrestricted 67.",
        "Coq checked the clean projection, including the full strip dependencies.",
        "Lean checked the finite power bounds and conditional limit.",
    ]:
        raise ValueError("Need the clock, clean projection and real-power checks together")
    return "L-T30c"


def replay_five_clock(root: Path) -> str:
    # The same test is mandatory in the separate five-register CI job.
    room_cases(root, "tests/test_chapter22_closing.py::test_distance_certificate_is_accepted[five]")
    return FIVE_CLOCK[0]


def replay_clock_reading(root: Path) -> str:
    # The printed remark also contrasts the free register-addition game.
    run = subprocess.run([sys.executable, "monograph/checks/ch22_mixclock.py"],
                         cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if ("S=3  free   [1, 2, 3, 5, 7, 9, 12]   pennies [1, 2, 3, 5, 7, 9, 13]"
            not in run.stdout.splitlines() or not run.stdout.endswith("failures: 0\n")):
        raise ValueError("missing free-addition clock comparison")
    return FIVE_CLOCK[1]


def replay_borrow_counter(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{borrow_counter.tex}") != 1:
            raise ValueError("missing seven-move proof in " + edition)
    with tempfile.TemporaryDirectory(prefix="borrow-counter-") as tmp:
        proof = Path(tmp) / "BorrowCounter.v"
        proof.write_bytes((root / "research/frame" / proof.name).read_bytes())
        reports = subprocess.run(["coqc", "-q", proof.name], check=True, cwd=tmp,
                                 stdout=subprocess.PIPE, text=True)
        if reports.stdout.splitlines() != ["Closed under the global context"] * 8:
            raise ValueError("incomplete borrowed counter proof")
        subprocess.run(["coqchk", "-silent", proof.stem], cwd=tmp, check=True)
    room_cases(root, "tests/test_borrow_counter.py")
    return "DIRTY"


def replay_binary_chain(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{binary_chain.tex}") != 1:
            raise ValueError("missing binary chain in " + edition)
    source = root / "research/uncomputation/algebraic/chains/BinaryChain.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(source.parent), str(source)],
                            cwd=root / LEAN, stdout=subprocess.PIPE, text=True, check=True)
    expected = ["'BinaryChain.reversible' does not depend on any axioms"]
    for name in ("turns", "constTerm", "computes", "sizes", "cost", "triangle",
                 "uniform", "bits", "subexp"):
        expected.append(f"'BinaryChain.{name}' depends on axioms: [propext, Quot.sound]")
    expected.append("'BinaryChain.one_impossible' depends on axioms: [propext]")
    if result.stdout.splitlines() != expected:
        raise ValueError("Unexpected binary chain proof reports:\n" + result.stdout)
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{chain_prices.tex}") != 1:
            raise ValueError("missing chain prices in " + edition)
    prices = source.with_name("ChainPrices.lean")
    result = subprocess.run(["lake", "env", "lean", "--root", str(prices.parent), str(prices)],
                            cwd=root / LEAN, stdout=subprocess.PIPE, text=True, check=True)
    expected = [
        "'ChainPrices.binary_output' depends on axioms: [propext]",
        "'ChainPrices.prices' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'ChainPrices.output_bit' depends on axioms: [propext, Quot.sound]",
        "'ChainPrices.output_cost' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ]
    if result.stdout.splitlines() != expected:
        raise ValueError("Unexpected chain price reports:\n" + result.stdout)
    room_cases(root, "tests/test_chain_blocks.py", "tests/test_chain_prices.py")
    return "BINARY-CHAIN"


def replay_two_reads(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{chain_reads.tex}") != 1:
            raise ValueError("missing two readings in " + edition)
    source = root / "research/uncomputation/algebraic/chains/AffineChain.lean"
    output = subprocess.check_output(["lake", "env", "lean", "--root", str(source.parent),
                                      str(source)], cwd=root / LEAN, text=True)
    names = ("two_reads", "attainable", "sufficient", "necessary", "restored", "clock")
    if output.splitlines() != [
            f"'AffineChain.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in names]:
        raise ValueError("Unexpected two-read proof reports:\n" + output)
    room_cases(root, "tests/test_two_reads.py")
    return "TWO-READS"


def replay_algebraic_chain(root: Path) -> str:
    base = root / "research/uncomputation/algebraic/chains"
    output = subprocess.check_output(["lake", "env", "lean", "--root", str(base),
                                      str(base / "WordChain.lean")], cwd=root / LEAN, text=True)
    if output.splitlines() != [
            "'WordChain.corner' does not depend on any axioms",
            "'WordChain.four' depends on axioms: [propext]",
            "'WordChain.compose' depends on axioms: [propext]",
            "'WordChain.rotations' does not depend on any axioms",
            "'WordChain.affine' depends on axioms: [propext]",
            "'WordChain.three' depends on axioms: [propext]",
            "'WordChain.cost' depends on axioms: [propext, Classical.choice, Quot.sound]"]:
        raise ValueError("Unexpected word proof reports:\n" + output)
    checks = subprocess.check_output([sys.executable, "strip.py"], cwd=base, text=True)
    if checks.splitlines()[-1:] != ["strip checks 320 mismatches 0"]:
        raise ValueError("strip price mismatch")
    subprocess.run([sys.executable, "pebble_regcheck.py"], cwd=base, check=True,
                   stdout=subprocess.PIPE)
    with tempfile.TemporaryDirectory(prefix="chain-tables-") as tmp:
        subprocess.run([sys.executable, str(base / "analysis.py")], cwd=tmp, check=True,
                       stdout=subprocess.PIPE)
        if (Path(tmp) / "tables.md").read_bytes() != (base / "tables.md").read_bytes():
            raise ValueError("stale chain comparison")
    return "ALG-CHAIN"


def replay_algebraic_tree(root: Path) -> str:
    base = root / "research/uncomputation/algebraic"
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{tree_calls.tex}") != 1:
            raise ValueError("missing partial-call proof in " + edition)
    standard = "[propext, Classical.choice, Quot.sound]"
    for module, reports in (
        ("Carry", {**dict.fromkeys(("correct", "count", "recurrence", "beats"),
                                    "[propext, Quot.sound]"), "growth": standard}),
        ("Four", {"cycle": "[propext]", "fold": "[propext]", "count": standard}),
    ):
        actual = subprocess.check_output(
            ["lake", "env", "lean", "--root", str(base), str(base / (module + ".lean"))],
            cwd=root / LEAN, text=True)
        expected = [f"'{module}.{name}' depends on axioms: {terms}"
                    for name, terms in reports.items()]
        if actual.splitlines() != expected:
            raise ValueError(f"unexpected {module} program proof reports:\n" + actual)
    room_cases(root, "tests/test_partial_calls.py")
    with tempfile.TemporaryDirectory(prefix="algebraic-tree-") as tmp:
        work = Path(tmp)
        for file in ("verify_all.py", "verify_hybrid.py", "regprog.py", "control.py",
                     "table.py", "pebble_marks.cpp"):
            (work / file).write_bytes((base / file).read_bytes())
        subprocess.run(["g++", "-O2", "-o", "pebble_marks", "pebble_marks.cpp"],
                       cwd=work, check=True)

        def compare(name, actual):
            if actual != (base / name).read_bytes():
                raise ValueError("algebraic tree replay differs in " + name)

        def script(name):
            return subprocess.check_output([sys.executable, "-E", name], cwd=work)

        compare("out/verify_log.txt", script("verify_all.py"))
        script("verify_hybrid.py")
        compare("out/table.md", script("table.py"))
        for file in ("results.csv", "results_hybrid.csv"):
            compare(file, (work / file).read_bytes())
        plays = sorted((work / "out").glob("play_*.txt"))
        if len(plays) != 18:
            raise ValueError("incomplete set of algebraic tree comparisons")
        for path in plays:
            compare("out/" + path.name, path.read_bytes())
        rows = []
        for h, marks in enumerate((7, 15, 31, 40), 2):
            lines = subprocess.check_output(
                ["./pebble_marks", str(h), str(h+1), str(marks), "reach"],
                cwd=work, text=True).splitlines()
            if lines[1:] != [f"marks<={m}: impossible" for m in range(marks+1)]:
                raise ValueError("unexpected reach below the space threshold")
            rows.append(" ".join(lines))
        if "\n".join(rows).split() != (base / "out/black_room_check.txt").read_text().split():
            raise ValueError("changed black pebble comparison")
    return "ALG-TREE"


def replay_calls(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{tree_calls.tex}") != 1:
            raise ValueError("missing whole-call proof in " + edition)
    source = root / "research/uncomputation/algebraic/Calls.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(source.parent), str(source)],
                            cwd=root / LEAN, stdout=subprocess.PIPE, text=True, check=True)
    expected = []
    for name in ("rectangle", "pair", "lower", "fork", "weighted", "whole", "formula",
                 "correct", "meets", "attain", "restore"):
        used = "[propext, Classical.choice, Quot.sound]"
        if name == "formula":
            used = "[propext, Quot.sound]"
        if name in ("correct", "restore"):
            used = "[Quot.sound]"
        expected.append(f"'Calls.{name}' depends on axioms: {used}")
    if result.stdout.splitlines() != expected:
        raise ValueError("Unexpected call proof reports:\n" + result.stdout)
    check = subprocess.check_output([sys.executable, "research/uncomputation/algebraic/three_reads.py"],
                                    cwd=root, text=True)
    if check != "All twelve orders excluded\n":
        raise ValueError("Incomplete three-bit exclusion")
    room_cases(root, "tests/test_tree_calls.py", "tests/test_three_reads.py")
    return "TREE-CALLS"


def replay_tour(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{chain_tour.tex}") != 1:
            raise ValueError("missing tour proof in " + edition)
    room_cases(root, "tests/test_bit_tour.py")
    return "TOUR"


def replay_service(root: Path) -> str:
    room_cases(root, "tests/test_service_delivery.py")
    return "SERVICE"


def replay_allowance_claim(root: Path) -> str:
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_room_budget.py::test_every_signed_three_stop_road_map")
    return "L-92b"


def replay_reserve_claim(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--site"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_book_ledger.py",
               "tests/test_room_budget.py::test_terminal_reserve_even_when_the_decoder_discards_everything")
    return "L-92c"


def replay_paper_site(root: Path) -> str:
    # The same clean compilation also checks the single-pair corollary in Linked.
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--site"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_sealed_paper.py::test_whole_dial_with_a_three_dimensional_reference")
    return PAPER_SITE


def replay_paid_messages(root: Path) -> str:
    room_cases(root, "tests/test_paid_messages.py")
    return "PRICE"


def replay_mark_one(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{separate_jobs.tex}") != 1:
            raise ValueError("missing split bound in " + edition)
    check_mark_proofs(root, (("FirstSplit.v", 6),))
    room_cases(root, "tests/test_one_more_mark.py")
    return "MARK-ONE"


def replay_joint_test(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_joint_floor.py"], cwd=root, check=True)
    room_cases(root, "tests/test_joint_floor.py", "tests/test_sealed_paper.py")
    return "JOINT-TEST"


def replay_paper_scope(root: Path) -> str:
    subprocess.run([sys.executable, "-m", "scripts.paper_scope"], cwd=root, check=True)
    room_cases(root, "tests/test_paper_scope.py", "tests/test_paper_tables.py",
               "tests/test_threshold_reports.py", "tests/test_sealed_paper.py",
               "tests/test_paper_clocks.py", "tests/test_joint_floor.py")
    return "PAPERS"


def replay_bin_range(root: Path) -> str:
    room_cases(root, "tests/test_bin_cuts.py")
    run = subprocess.run([sys.executable, "research/frame/check_bins.py"], cwd=root,
                         text=True, stdout=subprocess.PIPE, check=True)
    if run.stdout.splitlines() != [
        "Coq checked the fixed cuts, legal walk and clean price.",
        "Lean checked the loss of levels and the conditional limit.",
    ]:
        raise ValueError("Need both the moving cover and price proofs")
    return "MIX-RANGE"


def replay_paper_clocks(root: Path) -> str:
    subprocess.run([sys.executable, "research/uncomputation/tree_clock_tools/checked/check_first_rows.py"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_paper_clocks.py", "tests/test_paper_tables.py::test_tree_and_mark_tables")
    return "PAPER-CLOCKS"


def replay_paper_clock(root: Path) -> str:
    # Requires the matrix proof in PAPER_SITE and the independent checks in L-91b.
    room_cases(root, "tests/test_sealed_paper.py::test_one_pair_needs_independent_flips",
               "tests/test_sealed_paper.py::test_fair_flip_with_and_without_a_layer",
               "tests/test_room_budget.py::test_integer_certificates_for_printed_ceilings",
               "tests/test_phase_lifetime.py::test_pair_through_encoding_changed_controls_and_local_decoder")
    return PAPER_CLOCK


def replay_spec_memory(root: Path) -> str:
    # L-91b has already compiled the four PrintedMemory reports. Check the
    # full trace norm after a nontrivial decoder with a mixed input.
    room_cases(root, "tests/test_memory_spec.py::test_decoded_comparison")
    return SPEC_MEMORY


def replay_spec_service(root: Path) -> str:
    room_cases(root, "tests/test_memory_spec.py::test_scheduled_service",
               "tests/test_enlargement.py", "tests/test_appointment.py")
    return SPEC_SERVICE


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
        for file, reports in [(CERTIFICATION_SOURCE, 1), (READINGS + ".v", 34), (INTERFACE, 6)]:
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


POWER = "X:thiele_machine_math_spec:spec:same-power"
TRIALS = "X:thiele_machine_math_spec:spec:finite-trial-code"


def replay_power(root: Path) -> str:
    # Also checks all dialogue and projection declarations used by the
    # dependent reviews on fresh copies of the kernel sources.
    subprocess.run([sys.executable, "research/frame/check_tapes.py"], cwd=root, check=True)
    return POWER


def replay_trials(root: Path) -> str:
    room_cases(root, "tests/test_tape_views.py::test_equal_displays_and_total_can_hide_intermediate_charges",
               "tests/test_tape_views.py::test_full_code_and_replay_agree_while_the_display_fails")
    return TRIALS


def replay_clerk(root: Path) -> str:
    room_cases(root, "tests/test_tape_views.py::test_full_code_and_replay_agree_while_the_display_fails",
               "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[117j]")
    return "L-117j"


def replay_automatic(root: Path) -> str:
    room_cases(root, "tests/test_tape_views.py::test_first_stop_does_not_require_pressing_an_empty_table",
               "tests/test_tape_views.py::test_hidden_check_survives_a_full_tape_trace",
               "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[117k]")
    return "L-117k"


def replay_tapes(root: Path) -> str:
    room_cases(root, "tests/test_tape_views.py", "tests/test_book_ledger.py")
    return "TAPES"


GUARDS = "X:thiele_machine_math_spec:spec:four-doors"


def replay_guards(root: Path) -> str:
    # The original finite implementation uses fixed functions and numbers.
    # GuardTraces checks the unrestricted trace and value statements too.
    with tempfile.TemporaryDirectory(prefix="guard-") as tmp:
        for path, count in [(CERTIFICATION_SOURCE, 1), ("monograph/checks/ch16_four_doors.v", 3),
                            ("minimal/Representation.v", 0), ("research/frame/GuardTraces.v", 8)]:
            src = Path(tmp) / Path(path).name
            src.write_bytes((root / path).read_bytes())
            out = subprocess.run(["coqc", "-q", src.name], cwd=tmp, check=True,
                                 text=True, stdout=subprocess.PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"{path} has unexpected assumptions or missing results")
        subprocess.run(["coqchk", "-silent", "GuardTraces"], cwd=tmp, check=True)
    experiment = subprocess.run([sys.executable, "monograph/checks/ch16_reading_the_box.py"],
                                cwd=root, check=True, stdout=subprocess.PIPE, text=True)
    if experiment.stdout.splitlines()[-1:] != ["failures: 0 []"]:
        raise ValueError("Four Doors examples disagree with the guard results")
    return GUARDS


def replay_guard_case(root: Path, key: str, test: str) -> str:
    nodes = ["tests/test_guard_traces.py::test_" + test]
    if key.startswith("L-"):
        nodes.append("tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[" + key[2:] + "]")
    room_cases(root, *nodes)
    return key


HISTORY = "X:thiele_machine_math_spec:spec:raised-tells"
EDITIONS = "X:thiele_machine_math_spec:spec:editions"


def replay_history(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_history.py"], cwd=root, check=True)
    return HISTORY


def replay_editions(root: Path) -> str:
    experiment = subprocess.run([sys.executable, "monograph/checks/ch08_established.py"],
                                cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if experiment.stdout.splitlines()[-1:] != ["failures: 0"]:
        raise ValueError("The independent history counts failed")
    return EDITIONS


def replay_history_claim(root: Path, key: str) -> str:
    room_cases(root, "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[" + key[2:] + "]",
               "tests/test_history_scope.py::test_" + ("check_time" if key == "L-31" else "finish_count"))
    return key


BARE_TOLL = "X:thiele_machine_math_spec:spec:bare-toll"


def replay_bare_toll(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_handoff.py"], cwd=root, check=True)
    return BARE_TOLL


def replay_handoff(root: Path, key: str) -> str:
    experiment = "tests/test_handoff_scope.py::test_"
    ledger = "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared"
    if key == "L-63e":
        room_cases(root, ledger + "[63e]", experiment + "exchange_cards")
    elif key == "L-63f":
        result = subprocess.run([sys.executable, "monograph/checks/ch16_reusable_drawer.py"],
                                cwd=root, text=True, stdout=subprocess.PIPE, check=True)
        if result.stdout.strip() != ("486 two-stop board/start/limit cases passed; "
                                     "transient and unreachable cases passed. failures: 0"):
            raise ValueError("The two-stop drawer comparisons failed")
        room_cases(root, ledger + "[63f]", experiment + "capacity_from_arrival_packing")
    elif key == "CHECKS":
        room_cases(root, experiment + "bad_check_and_blank_paper")
    else:
        raise ValueError(f"No handoff test for {key}")
    return key


SINK = "research/uncomputation/decomposition/graphs/"


def replay_sink(root: Path) -> str:
    subprocess.run([sys.executable, SINK + "check_sink.py"], cwd=root, check=True)
    room_cases(root, "tests/test_sink.py::test_copy_and_move")
    return "SET-A"


def replay_return_cost(root: Path) -> str:
    room_cases(root, "tests/test_sink.py::test_free_and_paid_return")
    return "SET-B"


PACE = "research/uncomputation/decomposition/pace/"


def replay_reach_prices(root: Path) -> str:
    subprocess.run([sys.executable, PACE + "check_pace.py"], cwd=root, check=True)
    room_cases(root, "tests/test_sink.py::test_reach_prices",
               "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[T14]")
    return "L-T14"


def replay_clean_prices(root: Path) -> str:
    examples = subprocess.run([sys.executable, "monograph/checks/ch22_toll.py"],
                              cwd=root, text=True, stdout=subprocess.PIPE, check=True)
    if examples.stdout.splitlines() != ["failures: 0"]:
        raise ValueError("The independent strip replay failed")
    room_cases(root, "tests/test_sink.py::test_clean_prices",
               "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[T18]")
    return "L-T18"


def replay_strip_pace(root: Path) -> str:
    room_cases(root, "tests/test_sink.py::test_deadline_changes")
    return "SET-C"


def replay_input_cost(root: Path) -> str:
    room_cases(root, "tests/test_sink.py::test_input_location")
    return "SET-D"


def replay_three_offers(root: Path) -> str:
    run = subprocess.run([sys.executable, "research/uncomputation/decomposition/verify_E_proof.py"],
                         cwd=root, check=True, text=True, stdout=subprocess.PIPE)
    if run.stdout.splitlines() != [
        "0. pile facts, S <= 12: failures 0",
        "1. tag form of Phi, S <= 8, M <= 4: 3845 cases, failures 0",
        "2. P1: 719180 cases, failures 0; P2: 102740 cases, failures 0; D': 4095 cases, failures 0",
        "3. cut bound against strip_search, S <= 5: 756 cases, failures 0",
        "all ok",
    ]:
        raise ValueError("The cut or price comparison changed scope or failed")
    return "SET-E"


# Read all three publication diffs before refreshing these pins.
TREE = "research/uncomputation/decomposition/"


def replay_both_jumps(root: Path) -> str:
    subprocess.run([sys.executable, TREE + "check_tree.py"], cwd=root, check=True)
    return "T26-FULL"


def replay_tree_prices(root: Path) -> str:
    run = subprocess.run([sys.executable, "monograph/checks/ch22_wide.py"], cwd=root,
                         text=True, stdout=subprocess.PIPE, check=True)
    if run.stdout.splitlines() != ["failures: 0"]:
        raise ValueError("The independent Chapter 22 examples failed")
    room_cases(root, "tests/test_tree_home.py::test_long_table_structure",
               "tests/test_tree_home.py::test_stem_diagrams_match_the_rows",
               "tests/test_tree_home.py::test_damaged_stem_table",
               "tests/test_book_ledger.py::test_every_cited_gallina_name_is_declared[T26]")
    return "L-T26"


def replay_last_penny(root: Path) -> str:
    # TreeLaw is checked by T26-FULL, including the ceiling-free bounds.
    # Execute the one-spare construction on independent small heap boards.
    room_cases(root, "tests/test_tree_home.py::test_one_spare_leaves_only_the_root")
    return "X:thiele_machine_math_spec:spec:last-penny"


CENSUS = "X:thiele_machine_math_spec:spec:last-penny-reading"


def replay_census(root: Path) -> str:
    folder = root / "research/uncomputation/tree_marks"
    with tempfile.TemporaryDirectory() as tmp:
        meter = Path(tmp) / Path(CERTIFICATION_SOURCE).name
        meter.write_bytes((root / CERTIFICATION_SOURCE).read_bytes())
        base = subprocess.run(["coqc", "-q", "-noglob", meter.name], cwd=tmp,
                              stdout=subprocess.PIPE, text=True, check=True)
        if base.stdout.splitlines() != ["Closed under the global context"]:
            raise ValueError("Unexpected base certificate assumptions")
        proof = Path(tmp) / "Census.v"
        proof.write_bytes((folder / proof.name).read_bytes())
        reports = subprocess.run(["coqc", "-q", "-noglob", proof.name], cwd=tmp,
                                 stdout=subprocess.PIPE, text=True, check=True)
        if reports.stdout.splitlines() != ["Closed under the global context"] * 4:
            raise ValueError("Unexpected one-mark graph assumptions")
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", meter.stem, proof.stem],
                       cwd=tmp, check=True)
        exe = Path(tmp) / "census"
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(folder / "census.cpp"), "-o", str(exe)], cwd=root, check=True)
        result = subprocess.run([str(exe)], cwd=root, stdout=subprocess.PIPE, check=True)
        if result.stdout != (folder / "census.txt").read_bytes():
            raise ValueError("Incomplete or changed one-mark census")
    room_cases(root, "tests/test_mark_census.py")
    return CENSUS


MARKS = "research/uncomputation/tree_marks/"


def marked_tables():
    # The manifest is itself pinned. Include all raw outputs individually
    # so the gate detects changes even after the replay has finished.
    entries = {}
    for line in (ROOT / MARKS / "raw.sha256").read_text().splitlines():
        checksum, name = line.split()
        if not re.fullmatch(r"out[4M]/[M_Sh0-9]+\.txt", name):
            raise ValueError("Invalid tree clock filename")
        entries[MARKS + name] = checksum
    if len(entries) != 278:
        raise ValueError("Incomplete tree clock evidence")
    return entries


def check_mark_proofs(root: Path, files: tuple[tuple[str, int], ...], *, cases=False) -> None:
    folder = root / MARKS
    with tempfile.TemporaryDirectory() as tmp:
        names = []
        sources = [(root / CERTIFICATION_SOURCE, 1),
                   (root / "monograph/checks/ch22_toll.v", None),
                   (folder / "Frontier.v", 5)]
        sources.extend((folder / name, count) for name, count in files)
        if cases:
            generated = Path(tmp) / "AllRows.v"
            with generated.open("wb") as out:
                subprocess.run([sys.executable, "-B", "zone_cases.py"], check=True,
                               cwd=folder, stdout=out)
            sources.append((generated, 46 + 26))
        for source, count in sources:
            target = Path(tmp) / source.name
            if source != target:
                target.write_bytes(source.read_bytes())
            names.append(source.stem)
            run = subprocess.run(["coqc", "-q", "-noglob", source.name],
                                 cwd=tmp, check=True, text=True, stdout=subprocess.PIPE)
            if count is not None and run.stdout.splitlines() != ["Closed under the global context"] * count:
                raise ValueError("Unexpected assumptions in " + source.name)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *names], cwd=tmp, check=True)


def replay_mark_data(root: Path) -> str:
    check_mark_proofs(root, (("Gap.v", 3), ("Once.v", 1), ("Splice.v", 3),
                             ("Zones.v", 2), ("ZoneCheck.v", 2)), cases=True)
    room_cases(root, "tests/test_mark_gaps.py")
    return "MARK-DATA"


def replay_mark_wide(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{mark_savings.tex}") != 1:
            raise ValueError("missing wide-stock schedules in " + edition)
    check_mark_proofs(root, (("Gap.v", 3), ("Zones.v", 2), ("Three.v", 3),
                             ("Earlier.v", 2), ("CutPrice.v", 4), ("Greedy.v", 5),
                             ("Edge.v", 3)))
    room_cases(root, "tests/test_mark_savings.py")
    return "MARK-WIDE"


def replay_mark_split(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{greedy_cuts.tex}") != 1:
            raise ValueError("missing full-speed first cut in " + edition)
    check_mark_proofs(root, (("Earlier.v", 2), ("CutPrice.v", 4), ("Greedy.v", 5)))
    room_cases(root, "tests/test_greedy_cuts.py")
    return "MARK-SPLIT"


def replay_mark_growth(root: Path) -> str:
    check_mark_proofs(root, (("Gap.v", 3), ("Splice.v", 3), ("Zones.v", 2),
                             ("Speed.v", 4), ("Earlier.v", 2), ("CutPrice.v", 4)))
    room_cases(root, "tests/test_fastest_clean.py")
    return "MARK-GROWTH"


def replay_mark_clocks(root: Path) -> str:
    folder = root / MARKS
    check_mark_proofs(root, (("ShortFoot.v", 1), ("../tree_clock_tools/checked/Weave.v", 3),
                             ("JoinVisit.v", 6), ("Visit10.v", 3)))
    subprocess.run([sys.executable, "-B", "check_clocks.py"], cwd=folder, check=True)
    room_cases(root, "tests/test_mark_clocks.py", "tests/test_mark_turns.py")
    return "MARK-CLOCK"


def replay_tree_returns(root: Path) -> str:
    run = subprocess.run([sys.executable, TREE + "tree_stack_return.py"], cwd=root,
                         text=True, stdout=subprocess.PIPE, check=True)
    rows = run.stdout.splitlines()
    if (len(rows) != 33 or not all("ok True" in line for line in rows[:17])
            or not all(line.startswith(f"  whole tree h={h} ") and "ok True" in line
                       for h, line in enumerate(rows[18:23], 8))
            or not all(line.startswith(f"h={h} ") and "board empty True" in line
                       and "ok True" in line for h, line in enumerate(rows[23:31], 36))
            or rows[-2:] != ["N = 40 (h = 44): no usable strip board: True", "all ok"]):
        raise ValueError("Incomplete or failed return checks")
    room_cases(root, "tests/test_tree_home.py::test_foot_word",
               "tests/test_tree_home.py::test_post_24_on_the_tree",
               "tests/test_tree_home.py::test_unfold_both_legs",
               "tests/test_tree_home.py::test_search_errors_cannot_exclude_board",
               "tests/test_tree_home.py::test_return_intersections")
    return "RETURN-BASE"


def replay_return_gap(root: Path) -> str:
    # T26-FULL builds and kernel-checks ReturnGap.both_routes. Check
    # the actual hinge moves and the finite cut independently as well.
    room_cases(root, "tests/test_tree_home.py::test_side_exchange_return",
               "tests/test_tree_home.py::test_bare_foot_at_39")
    return "RETURN-44"


def replay_tall_return(root: Path) -> str:
    # T26-FULL checks TallReturn.tall_return, including the full lower
    # bound. Independently replay the last-payment test on explicit boards.
    room_cases(root, "tests/test_tree_home.py::test_last_mark_on_the_strip")
    return "RETURN-69"


def replay_sharing(root: Path) -> str:
    subprocess.run([sys.executable, "research/uncomputation/tree_clock_tools/checked/check.py"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_tree_sharing.py::test_interleavings_with_dips_and_restarts",
               "tests/test_tree_sharing.py::test_printed_thirteen_places",
               "tests/test_tree_sharing.py::test_eleven_turns",
               "tests/test_tree_sharing.py::test_fourteen_places",
               "tests/test_tree_sharing.py::test_fifteen_places",
               "tests/test_tree_sharing.py::test_sixteen_places",
               "tests/test_tree_sharing.py::test_extra_leaves",
               "tests/test_tree_sharing.py::test_three_peak_loans",
               "tests/test_tree_sharing.py::test_equal_peak_profiles_can_need_different_continuations")
    return "TREE-WEAVE"


def replay_merge(root: Path) -> str:
    subprocess.run([sys.executable, "research/uncomputation/tree_clock_tools/checked/check_hills.py"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_tree_hills.py")
    return "TREE-MERGE"


def replay_ranks(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_ranks.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_ranks.py")
    return "TREE-RANKS"


def replay_branches(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_branches.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_branches.py", "tests/test_tree_early.py")
    return "TREE-BRANCHES"


def replay_fill(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_fill.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_fill.py")
    return "TREE-FILL"


def replay_cards(root: Path) -> str:
    subprocess.run([sys.executable, "research/uncomputation/tree_clock_tools/checked/check_layers.py"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_tree_cards.py::test_pocket_walks",
               "tests/test_tree_cards.py::test_card_table_and_false_shortcut",
               "tests/test_tree_cards.py::test_shortcut_needs_both_free_changes",
               "tests/test_tree_cards.py::test_two_independent_searches")
    return "TREE-CARDS"


def replay_photo(root: Path) -> str:
    tools = root / "research/uncomputation/tree_clock_tools/checked"
    subprocess.run([sys.executable, str(tools / "check_layers.py"), "--nine"],
                   cwd=root, check=True)
    subprocess.run([sys.executable, str(tools / "check_photos.py")], cwd=root, check=True)
    room_cases(root, "tests/test_tree_profiles.py", "tests/test_tree_photographs.py")
    return "TREE-PHOTO"


def replay_nine(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_six.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_nine_slots.py")
    return "TREE-NINE"


def replay_tree_routes(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_routes.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_routes.py")
    return "TREE-ROUTES"


def replay_tree_ten(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_ten.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_ten_slots.py")
    return "TREE-TEN"


def replay_tree_eleven(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_eleven.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_wide_tree_cards.py", "tests/test_tree_ranks.py")
    return "TREE-ELEVEN"


def replay_tree_twelve(root: Path) -> str:
    checked = root / "research/uncomputation/tree_clock_tools/checked"
    # A hosted CI job ends after six hours. The progress job can finish from
    # stages built by earlier jobs on the same commit. Sign-off cannot.
    staged = os.environ.get(TREE_TWELVE_STAGES)
    command = [str(checked / "stage_twelve.py"), staged] if staged else [str(checked / "check_twelve.py")]
    subprocess.run([sys.executable, *command], cwd=root, check=True)
    room_cases(root, "tests/test_wide_tree_cards.py", "tests/test_tree_ranks.py")
    return "TREE-TWELVE"


def replay_lamps(root: Path) -> str:
    # Chapter 10 defines a structural ruler. A read fault acts on the
    # report alone, so no hardware reliability test follows from it.
    room_cases(root, "tests/test_lamps.py")
    return "RULER"


def replay_tree_prune(root: Path) -> str:
    tall = root / "research/uncomputation/tree_clock_tools/checked/check_tall.py"
    subprocess.run([sys.executable, str(tall)], cwd=root, check=True)
    command = root / "research/uncomputation/tree_clock_tools/checked/check_prune.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_threshold_reports.py")
    return "TREE-PRUNE"


def replay_thresholds(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_corners.py"
    subprocess.run([sys.executable, str(command), "--printed"], cwd=root, check=True)
    room_cases(root, "tests/test_paper_tables.py::test_tree_and_mark_tables",
               "tests/test_threshold_reports.py", "tests/test_one_peak.py")
    return PAPER_THRESHOLDS


def replay_tree_plan(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_corners.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_threshold_reports.py")
    return "TREE-PLAN"


def replay_tree_offers(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_supply.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    subprocess.run([sys.executable, str(command.with_name("check_addresses.py")),
                    "--check-order"], cwd=root, check=True)
    room_cases(root, "tests/test_tree_offers.py")
    room_cases(root, "tests/test_tree_addresses.py")
    return "TREE-OFFERS"


def replay_tree_spare(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_spare.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_spare.py")
    return "TREE-SPARE"


def replay_timed_visit(root: Path) -> str:
    for edition in (WORKINGS, SPEC):
        if (root / edition).read_text().splitlines().count(r"\input{tree_handoff.tex}") != 1:
            raise ValueError("missing timed visit proof in " + edition)
    room_cases(root, "tests/test_timed_visit.py")
    return "TREE-PREFIX"


CREDITS = "X:thiele_machine_math_spec:spec:computes-credits"
CREDIT_CHECKS = (SETTLES, LATE, "X:thiele_machine_math_spec:spec:zermelo",
                 "X:thiele_machine_math_spec:spec:diagonal")


def replay_credits(root: Path) -> str:
    subprocess.run(["lake", "build", "Mathlib.Dynamics.Ergodic.Conservative"],
                   cwd=root / LEAN, check=True)
    proof = root / "research/frame/Recurrence.lean"
    report = subprocess.check_output(["lake", "env", "lean", str(proof)],
                                     cwd=root / LEAN, text=True)
    base = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    free = "does not depend on any axioms"
    expected = [f"'Recurrence.{name}' {base}" for name in ("visits", "noGap", "constantOnRuns")]
    expected += [f"'StableReading.{name}' {base if name == 'eitherAnswer' else free}"
                 for name in ("stableCore", "greatest", "eitherAnswer", "ever")]
    if report.splitlines() != expected:
        raise ValueError("Unexpected recurrence or stability assumptions: " + report)
    room_cases(root, "tests/test_machine_sources.py")
    return CREDITS


def replay_deed_sources(root: Path) -> str:
    command = root / "research/frame/record_sources/deeds.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_deed_sources.py")
    return "L-22"


def replay_record_sources(root: Path) -> str:
    command = root / "research/frame/record_sources/verify.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_record_sources.py")
    return "L-60d"


def replay_tree_meeting(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_meeting.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_meeting.py")
    return "TREE-MEETING"


def replay_tree_seven(root: Path) -> str:
    command = root / "research/uncomputation/tree_clock_tools/checked/check_seven.py"
    subprocess.run([sys.executable, str(command)], cwd=root, check=True)
    room_cases(root, "tests/test_tree_seven.py")
    return "TREE-SEVEN"


def replay_phase_cut(root: Path) -> str:
    """Check the two retained parts against the original conditional estimate."""
    subprocess.run(["lake", "build", "ThieleBook.SealedMemory"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--retained"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_phase_lifetime.py::test_retained_weights_and_loss_without_common_basis",
               "tests/test_phase_lifetime.py::test_pair_through_encoding_changed_controls_and_local_decoder")
    return "PHASE-CUT"


def replay_phase_code(root: Path) -> str:
    """Rebuild the sealed protocol, then the construction and its assumption checks."""
    subprocess.run(["lake", "build", "ThieleBook.SealedMemory"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--construction"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_phase_lifetime.py::test_two_votes_in_six_wires_without_reset",
               "tests/test_phase_lifetime.py::test_reused_voting_wires_with_every_old_note_in_the_box")
    return "PHASE-CODE"


def replay_phase_orbits(root: Path) -> str:
    """Check the restricted proof without invoking the unrestricted lifetime theorem."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_orbits.py"], cwd=root, check=True)
    room_cases(root, "tests/test_phase_lifetime.py", "tests/test_phase_orbits.py",
               "tests/test_orbit_cards.py")
    return "PHASE-ORBITS"


def replay_phase_general(root: Path) -> str:
    """Check both bounds together at fixed noise and Bell target in the original protocol."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py"], cwd=root, check=True)
    room_cases(root, "tests/test_phase_lifetime.py", "tests/test_phase_orbits.py")
    return "PHASE-GENERAL"


def replay_appointment(root: Path) -> str:
    """Include the unital quantum ceiling, beyond the two classical schedules."""
    subprocess.run(["lake", "build", "ThieleBook.SealedMemory"], cwd=root / LEAN, check=True)
    source = root / "research/frame/Appointment.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(source.parent), str(source)],
                            cwd=root / LEAN, stdout=subprocess.PIPE, text=True, check=True)
    expected = [f"'Appointment.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ("outside", "fixed", "total", "limit")]
    if result.stdout.splitlines() != expected:
        raise ValueError("Unexpected appointment proof reports:\n" + result.stdout)
    room_cases(root, "tests/test_appointment.py")
    return "APPOINTMENT"


def replay_refill(root: Path) -> str:
    """Check both bounds on the same controller and reset model."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_refill.py", "--both"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_phase_refill.py", "tests/test_phase_lifetime.py")
    return "REFILL"


def replay_memory(root: Path) -> str:
    """Carry the actual joint state through the scheduled deliveries and decoder."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_enlargement.py"], cwd=root, check=True)
    room_cases(root, "tests/test_enlargement.py", "tests/test_appointment.py",
               "tests/test_room_budget.py", "tests/test_phase_lifetime.py")
    return "MEMORY"


def replay_memory_claim(root: Path) -> str:
    """Require the ledger's independent matrix, scalar and fresh-supply checks."""
    subprocess.run([sys.executable, "research/frame/check_memory.py"], cwd=root, check=True)
    room_cases(root, "tests/test_memory_reports.py", "tests/test_book_ledger.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_dephasing.py]",
               "tests/test_room_budget.py::test_integer_certificates_for_printed_ceilings")
    return "L-91b"


def replay_width(root: Path) -> str:
    """Require both applications of the common finite bound and both limits."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_width.py"], cwd=root, check=True)
    room_cases(root, "tests/test_phase_width.py", "tests/test_phase_refill.py",
               "tests/test_alarm_schedule.py")
    return "WIDTH"


def replay_comparison(root: Path, key: str, script: str, cases: tuple[str, ...]) -> str:
    """Rebuild all required bounds before testing the printed numbers."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, f"research/frame/check_{script}.py"], cwd=root, check=True)
    room_cases(root, *cases)
    return key


def replay_comparison_claim(root: Path, key: str, cases: tuple[str, ...]) -> str:
    """After the required formal replay, check the mapped row and independent arithmetic."""
    room_cases(root, "tests/test_book_ledger.py", *cases)
    return key


def replay_chairs(root: Path, test: str) -> None:
    subprocess.run([sys.executable, "research/frame/check_chairs.py"], cwd=root, check=True)
    room_cases(root, "tests/test_chairs.py::" + test, "tests/test_book_ledger.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_keeping.py]",
               "tests/test_chairs.py::test_refuse_a_changed_or_missing_report")


def replay_even(root: Path) -> str:
    replay_chairs(root, "test_even_columns_and_a_single_leak")
    return "L-90"


def replay_support(root: Path) -> str:
    replay_chairs(root, "test_full_range_and_coherent_inputs")
    return "L-91"


def replay_entries(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_entries.py"], cwd=root, check=True)
    room_cases(root, "tests/test_entries.py", "tests/test_book_ledger.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_dephasing.py]")
    return "L-91c"


def replay_pure_returns(root: Path) -> str:
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--returns"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_book_ledger.py", "tests/test_six_returns.py")
    return "L-91j"


def replay_mirror(root: Path) -> str:
    """Check the reflection law, all basis changes and both experiments."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--bridge"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_card_record.py", "tests/test_phase_lifetime.py")
    return "MIRROR"


def replay_synthesis(root: Path) -> str:
    """Rebuild the shared argument with both exact return tests and the same schedule."""
    subprocess.run(["lake", "build", "ThieleBook.LastLayer"], cwd=root / LEAN, check=True)
    subprocess.run([sys.executable, "research/frame/check_two_budgets.py", "--synthesis"],
                   cwd=root, check=True)
    room_cases(root, "tests/test_alarm_schedule.py", "tests/test_card_record.py",
               "tests/test_phase_lifetime.py", "tests/test_book_ledger.py")
    return "SYNTHESIS"


def replay_crossing(root: Path) -> str:
    source = root / "research/frame/Crossing.lean"
    result = subprocess.run(["lake", "env", "lean", "--root", str(source.parent), str(source)],
                            cwd=root / LEAN, stdout=subprocess.PIPE, text=True, check=True)
    names = ("score_formula", "continuous_score", "through_zero", "square", "ordered",
             "pair", "sum_pairs", "slope", "backwards")
    expected = [f"'Crossing.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    if result.stdout.splitlines() != expected:
        raise ValueError("Unexpected crossing proof reports:\n" + result.stdout)
    room_cases(root, "tests/test_book_ledger.py", "tests/test_crossing.py")
    return "L-91n"


def replay_mixed_delivery(root: Path) -> str:
    subprocess.run([sys.executable, "research/frame/check_mixed.py"], cwd=root, check=True)
    room_cases(root, "tests/test_book_ledger.py", "tests/test_mixed_delivery.py")
    return "L-91m"


def replay_voting(root: Path) -> str:
    """Both ledger claims depend on this fresh build and its assumption checks."""
    subprocess.run([sys.executable, "research/frame/check_reservoir.py"], cwd=root, check=True)
    room_cases(root, "tests/test_reservoir_ages.py")
    return "TWO-AGES"


WRITTEN = {
    BOOK: "f85d87230127320864f7f9cbbddf49ee1d4a17eaa383a1d4c31491be1bc43595",
    WORKINGS: "f7d23600ce40fda74ef5c605ff3236a185c43978cf0bee1d327c3c763b2c0362",
    SPEC: "efa92a312a19b24ef66df58ea536f81a86d918332f4003266041c80a210f2995",
    MAP: "b3f72c0a4fe8754fb2b48a9f7db540f97504071943785cfdd2f8b9385fe995ec",
}

OUTCOME_LABEL = "X:thiele_machine_math_spec:spec:outcome-label"
OUTCOME_CHECK = "research/frame/record_sources/outcome.py"
OUTCOME_EVIDENCE = {
    **WRITTEN,
    "research/frame/Outcome.lean": "93efa6c0364cd6c1b78853481576799be74afe92e4501e7f97fc70ca5a0a4ee8",
    "research/frame/record_sources/outcome.md": "358caee019c5f8b10bd633a54f160e234dbc5a0253713582be4c931836962b5d",
    "research/frame/record_sources/outcome.py": "8888d7301a07c5dd9883b0880be8225550d4757296ddd8ef3d2d127a0586e202",
    "research/frame/record_sources/outcome.json": "d362032482c17a39109b90986bb0d0b1bcfd7ef88fe3383e79f0ce9b45c8c395",
    "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
    "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
}

BOUNDED_LADDER = "X:thiele_machine_math_spec:spec:bounded-ladder"
LADDER_CHECK = "research/frame/record_sources/hierarchy.py"
LADDER_EVIDENCE = {
    **WRITTEN,
    "research/frame/Hierarchy.lean": "c9411e19b34e3dda8b6eb7d9593d7aaa949603e76595d608035193f3b1b4d6fc",
    "research/frame/record_sources/hierarchy.md": "ecfa4619b39aa7c0c4af94cfea63b44737da80387aad1aa9b2bb28955f8b1c63",
    "research/frame/record_sources/hierarchy.py": "05069c647472a6b96ea7ae54667ac49257f989e85f8b2607ccda29bd28d5bae4",
    "research/frame/record_sources/hierarchy.json": "d400990828a7fdec21b8e71b14beda09c94b13904b3f4c98d82015f06618420e",
    "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
}


def replay_ladder_sources(root: Path, batch=None) -> str:
    room_cases(root, "tests/test_hierarchy_sources.py")
    return BatchReplay(LADDER_CHECK, "L-63c")(root, batch)


TREE_BRANCHES = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
    "monograph/tree_routes.tex": "b13e89675910693eb8e207f6c83538ab546c4ed897ffd523ddbf0f6ce4568d65",
    "monograph/tree_join.tex": "e6716e9713d377f01186cb5259956da2bdbd4a110eadf1d3ce4b635eda85e0ae",
    "monograph/tree_nine.tex": "3b0a7151aed36e67a930c9b5fefdde0bfed997b26f9b2d5c0bae4d7304a18888",
    "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
    "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
    "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
    "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
    "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
    "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
    "research/uncomputation/tree_clock_tools/checked/Join.v": "fa78fd524dd2f60f2400420d38538ae43b0733b467a323f50cafc5d8c9bc388b",
    "research/uncomputation/tree_clock_tools/checked/Five.v": "401a8d4d0d910cd34ac93980b59101b72674347bccd927b84fb24a0dbff7e210",
    "research/uncomputation/tree_clock_tools/checked/Quick.v": "5754f8b2d2f7cc25ec5ea39deb96b2867be6fcf1941dd8397b6e494966317bd0",
    "research/uncomputation/tree_clock_tools/checked/Both.v": "c4448fea7ce56c787950ec41421e7095341423db22d10f4b5cc4637e4ded9cda",
    "research/uncomputation/tree_clock_tools/checked/nine_slots.py": "58c3b7b8b359c55b93a6a444c3b01a71bf604fe515cb64e73dfe5588edd5776c",
    "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
    "research/uncomputation/tree_clock_tools/checked/photographs.py": "88299a0e4a8b160d41590a5c8c7f5fd7693d63533f396f2b185d542288c34f8d",
    "research/uncomputation/tree_clock_tools/checked/try_profiles.py": "ab1f675fc5219ee61a415fbf30bd6a74c0be2633a52679d5195845989d1a9890",
    "research/uncomputation/tree_clock_tools/checked/large_sides.py": "598cbd0fffb9309d3f03474b458c85e191eca72337418c028e19a0fd43ac8f25",
    "research/uncomputation/tree_clock_tools/checked/grid_code.py": "c2c0953accefe64010a0c7b700ca503ac4f10117564b5dcdb13a56cf77a2ef06",
    "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
}


LEVER_EVIDENCE = {
    **WRITTEN,
    LEVERS: "2f6198d9a2f4143c93e4af287da88f82339320c8d8ec7539bda5534f5838118b",
}


GRID_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/checks/ch21_grid.v": "9f55202311e486f2445e6fede0ed68c6a57ae3fba9b3ec7231d28e3bd153a2de",
    "minimal/CommutingGrid.v": "968a935da9ac2a6872610d62190858626e2e0aaaf9b6a74f6835ce3876fe5108",
    "research/frame/GridFit.v": "8ca26ab8d4696a825ad2b246e29c04357237af60bfbd6a9a72df74d3187642b3",
    "monograph/figs/ch21-levers.tex": "2164afb71000b05059c4ace0c22db7906ab4cae023a168257d1b1266437d4f14",
    "monograph/figs/ch21-triangle.tex": "cf3fd4f4a0c500f0fd1eb8bcbca26a3f4a8b7acc2266fdbf9083581e124f747a",
    "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
    "tests/test_grid_places.py": "2a2732a01ed2dc9662cbf114126a75524d5032c17b26bd6fcc933d87fba082af",
    "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


TRAIL_EVIDENCE = {
    **LEVER_EVIDENCE,
    "monograph/checks/ch21_levers.v": "92232310228c889ad31ffec8ebcf8613f57822b9635b153131edc1239f29b399",
    "monograph/checks/ch21_levers_boxes.v": "8f3a6d070c98f7088ba5566713d27a0ec0c507dc7471a1af7cb4c271064d71dd",
    "monograph/checks/ch21_levers_forever.v": "5d56f02e1093f6296c59a4c1b40968d3b6399183becce11b20976b2f14cd96d7",
    "minimal/CompleteHost.v": "b79e93f1c77e2354a5ae40d9b69eb994b275ec123ff7619744db334fd72941fd",
    "minimal/TwoArms.v": "3f3efcb67b61159a6f7b05f21401d7dd7a6bb9fd5c56fe2e08dc66cdc0c0d769",
    "research/frame/check_levers.py": "eec3e703c8afd370a4723fda04d65c3e1681703cad24efc594a67ace8b1f35f6",
    "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
    "tests/test_lever_trails.py": "0a2c3cc6502fe1c806d85906eb2644505c0f63e19a1df01e057d3856b560b6ab",
    "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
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


OUTSIDE_EVIDENCE = {
    **BUTTON_EVIDENCE,
    "monograph/button_room.tex": "ba46d41e59a2d8506e1d9f27579a16b45fc9c152ef7b07a9a688183bba9bec72",
    "research/frame/button_room.md": "8b72bf66d1ae20dd76a46f16bcb94f7648018beb6e6fa04b8b273ff22b7dd064",
    "research/frame/OutsideRoom.lean": "c2763c32755862374d04ffefd1b9eb8e914966919352276b1aa91d2118f62b62",
    "research/frame/ButtonLaw.v": "740f81024785ca90331d167de8f87fa8926d470949d297742b83884b17d8f997",
    "research/frame/check_button_room.py": "f3bb04afc1740e796fe74af5112a9bb9acd433a58f3129fbb7a09ca739448124",
    "monograph/checks/lean/lakefile.toml": "a4bf8da17d2a68aded91c526f864899f95afe8174a6fb213aa6548ec60142d41",
    "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
}


DESK_LIMIT_EVIDENCE = {
    "monograph/desk_play.tex": "4480ccbb64923e2bb6a1c21370bd53a6736285c23d35b6f9340d0f391cd8b7fe",
    "tests/test_stationary_play.py": "5889b8030a58640954bb3f869ef9b2cdbfdc8e730898e1979628f4f4f192ef07",
    "research/frame/growth/row_play.json": "2133eeb425230a5dcd1bd738e526b9750b101a5a8a164d56bcdc2c7a26ff1bc6",
    "research/frame/growth/row_play.md": "1d5ad458eab43280df6caa90eef68b38711f9990d5c4298d740e75fccbfef338",
    "research/frame/growth/row_play.py": "f0ee6e8c37bfb231f41ae30af39d244a8161aef14d9802e109b6ecb5a44fb54a",
    "monograph/desk_pole.tex": "4492cac8029a5e73aadd3cec6ea990527459733c05c00ea1235e89173f8fd8c0",
    "research/frame/DeskPole.lean": "a9b8ca46b49762ea8d09007698f42def6ce60c2c5c6513fa7b3ab34a1338141f",
    "research/frame/DeskSeries.lean": "3922c165d1ed23d0f695f932186b22fff9c6d511c29afbc88be37f16be67ba6d",
    "research/frame/DeskResolvent.lean": "43b10e25386fec186377de175d52e3a91688c2ad214ee5aa74ac68f490646cbf",
    "research/frame/StationaryPlay.lean": "c854a3649ccbf11828d22c005dc428886b0147821c71696555d811da497a38da",
    "research/frame/DeskShape.lean": "4bb5a77692bf971d33cdcbb7743c18d1e2f9bf5908a79a1de0c4f04e58140939",
    "monograph/desk_degree.tex": "ec553a79b7e40f5c8cc9ea25fac279b1d89bee510d9ae734943fd6552ba29bd1",
    "research/frame/DeskGrowth.lean": "3d89af5c6d3d140c036020b509cf98ac99f7f28c63c0a7b2b8775ae7f9386187",
    "research/frame/DeskWave.lean": "0797e5f96511cd82bb97d90300738c696c074dab272adcf656e6db5b8100815b",
    "research/frame/DeskProfile.lean": "842ecf603dc5882ce0f4aebeac37d3253b31586eabc0d5e28706e902daa62ed0",
    "research/frame/DeskCritical.lean": "557a2156208fdb112d8108fb86c19949642706fd1cb9662c8b2424cca902ea5a",
    "research/frame/DeskRound.lean": "fcd7a38ff90b720534786dfc2f3118a1e76be9d15cda81406f903f7503060749",
    "research/frame/DeskColumns.lean": "daf68ba7209fc4e9d2200ba217e971e8acdf588a867e3dc47ec36c01101d83d8",
    "research/frame/DeskClip.lean": "001835a2c0b09062874d934d571a78180a15ebb975c9c2e00a55dc310bd525f4",
    "research/frame/DeskRational.lean": "f6a42e72bb10269a9786ad54e5c27b64a0deb1129f538f4281003789bb1ec180",
    "research/frame/DeskDiscount.lean": "d248249d48f1a2307d3a059005a68ffd425dab0f5f0428b1f57e0ac8e7a0a09e",
    "monograph/desk_spectrum.tex": "7e2732309071de94880c2bddd79af20b940aaada4201dd784aafe9b95d6a8a55",
    "research/frame/DeskSpectrum.lean": "7ccd49c86a452af7f0c4ed87c016856a00552875e8f9167747debb01f4185622",
    "research/frame/DeskPolicy.lean": "a47d234780ce6ddcd838f64a5dc24ae1d20a8c9a8a74292fd1c2c54567360562",
    "monograph/desk_threshold.tex": "4a2995937cf7cdf990b0c9e40895b2a84fe8ee47b8b9ded9270175ad3c853bea",
    "tests/test_desk_threshold.py": "2614ed71396581db0577d0e05d17adc7ac1f6c7ec3ff8a3a60256658a81df12a",
    "research/frame/growth/threshold.py": "0720d2b42dc6ed5cdb8c3891fcf9fe9ae709ab267db4cf9e1f2d02d8d9c2fa3c",
    "research/frame/DeskThreshold.lean": "fa46139b08def1783919f38ccaa716f06b3f89eaecf4222a449cd7c1f3d10b55",
    **OUTSIDE_EVIDENCE,
    "monograph/desk_paths.tex": "f7e4331b027281b76d2bf664906a7ba5c9585b3e670a94b3b0e5c61d66d20021",
    "research/frame/growth/paths.py": "599b280c827c564f786f74be7668862e27b814cdbff80e541b23a3a0870de660",
    "research/frame/MarkedWalk.lean": "4017d13f31847b4394f8565f23a17ecac9fbbe790759c376baa0747926bbf64c",
    "monograph/desk_reserve.tex": "bf907d25386d297b14e06ac1402d16ca141c8b34b85e9be30da40485924a49d3",
    "research/frame/ReserveButtons.v": "048a8045d199b54518bc75873544e69ec8364e741c255f63f3e806df1106ee23",
    "research/frame/ReserveDesk.lean": "75431875dd3fe78c65385aa40e69f8fc06f8ca9c1cd5a6e8984fa3447aaf3cba",
    "research/frame/Degree.lean": "b480dee028f648ecb0dbacd9ab0fef2b0c355de827d3b315d02332465e26b54a",
    "research/frame/FixedWheel.lean": "d23c6c1a5da86f5b4735477989822f8f6a1ecd151047e73381dc0cb79fd16352",
    "research/frame/KrausDesk.lean": "79814da2edf59c3edc17e93e398be65bdca88edef0e6ee8a48d0ebddf4a1fbdd",
    "research/frame/ReserveGap.lean": "3818b47c75e411b3d3d810f2dfd43cb1aceacda171c3922e56c599087b1faeb7",
    "research/frame/definition_audit.md": "e6fb945f7c058c4c2e017ef9b491aaa2ae618f319c40e01dcbbcb1b183a483b5",
    "research/frame/growth/certificate.py": "eff5d4a5105804a22a6603e66fb5f301acb0c726794ab786f23b4a10f62cc1dd",
    "research/frame/growth/certificate.md": "40c6c30fe56f332b3daeb4b1902f76ddb1ab8e7220fa77e3af31370932cf3243",
    "research/frame/growth/reserve.py": "127943b4bc5ca4dd55b274e5d9779e566e0c1ac2841c4c47d97e906e892b0f9a",
    "research/frame/growth/reserve.md": "b66972caec751195bbe325ae6ea9495eb1626ee0d00fa3492eddaae612fe4bff",
    "tests/test_desk_certificates.py": "107911a794d5a28b74ae328af76ea928d7e7f26ed93d599676649a6e7d616c77",
    "monograph/quantum_desk.tex": "2b296ed58ffa9e47bed8cf61741ae0a29d5b639f818e4ffb010efb6deb4c8df0",
    "monograph/desk_loss.tex": "cf86fdea649dbec0304acfca73482af7c7cdc58979436a006829f761eaf8cf93",
    "monograph/desk_forever.tex": "f1b4af2fd896595fc309e4dd681793f18de3b2a4ec244f23cf230aae97ce640d",
    "monograph/desk_rate.tex": "4453d67e63e7d58e89b5b74a8a1a0fc1c547bbb8213985bfcea0720f551eeb26",
    "research/frame/check_desk_limits.py": "51b89a6c2c5314c8914ae776a1513be6fa4d2d54fae327e753f81aad29b0ef78",
    "research/frame/DeskCounts.v": "21db9b142952ac54f39473473811956d0ee9c56a0c8dd5d4f08918ef45e35c06",
    "research/frame/QuantumDesk.lean": "2635023cb325c6d7c901e0a0999c02a1d2787c34e3c0a59466f95e1a326f5dcc",
    "research/frame/DeskLoss.lean": "935047a151bc0e0de80786903773ff29a2a9f53f426f6781894b4f7720629aa2",
    "research/frame/DeskForever.lean": "13725734c9ad90cf74e77977ffce3a701b23b8b06560093c2058c6fdd3b8c3db",
    "research/frame/DeskRate.lean": "e80add0c6f1ab83964d9417a8bbb45d02985c7ea7014c29e4176450c698a299f",
    "research/frame/desk_limits.py": "1c99196416de6f3ad4987d178c77ca95f5822cb7b4f8ad81e3d9855d518a88cf",
    "research/frame/desk_limits.md": "a6ebb25786e6448dd66e7794129364caeb2ed2c96e98b3663a3d14f4d9a75cec",
    "research/frame/button_room.py": "aaa685fe215fe03e2f1ced1830552626009fe407d6f033b201eedf952926208f",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/test_desk_limits.py": "734fee4cf4f851c76d96055c3480bd786625616d2bb335583282daa71e78d75e",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "research/frame/EqualDenominator.lean": "8a8d68a901d5a4a771f2234599d3e92fe7834bda0798b6b067c19bd96755b380",
    "research/frame/TwoSettings.lean": "a88c6607d928496726df278d45ef6e891aa0cab628b78ce942f07acaa208182d",
    "research/frame/growth/stationary.md": "4c1ed95fac1e10a9bcdf6b8994b7b637c4b74eac53df7286dc5aa80eaa8feafa",
    "research/frame/growth/stationary.json": "9a40b1b8826f3b25c30b7f990ef7b14490cf5621f732aab51b7d1acb8427750a",
    "research/frame/growth/stationary.py": "0b2d637b795b21cbfd818389a525b3e0e224d9b8f5ac1e515ef97d4a03fac50f",
    "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
    "tests/test_stationary.py": "071a3be78a64a40679a8fd138e6f3fd6891ddc7cfe6444c69cc7fb56aee398e1",
}

DESK_LIMIT_SCOPES = {
    "X:thiele_machine_math_spec:spec:quantum-desk": (
        "71e9846e511761ea486e5cd2d33cdd03d3095c1c6b57fac06e8ab9b7c332eae9",
        (OUTSIDE_ROOM,),
    ),
    "L-92e": (
        "fd47e7d08aa59286efb4933542b3d94e41c69ab4ec400f4fb341ee5b8bb7bfaa",
        ("X:thiele_machine_math_spec:spec:quantum-desk",),
    ),
    "X:thiele_machine_math_spec:spec:desk-loss": (
        "7e41f4478eff0584f4a119ae93de590555bb0a7fe019ead1d73f938ed42e988d",
        (OUTSIDE_ROOM,),
    ),
    "L-92f": (
        "41efc5602814255f19e8d3fd7a6417c6c29eee9537f9352927ec9948026b4724",
        ("X:thiele_machine_math_spec:spec:desk-loss",),
    ),
    "X:thiele_machine_math_spec:spec:desk-forever": (
        "62c72be93af4d197659f7b1a4f30974a2a2c043d74cb471a0f6d1583c363e5f1",
        (OUTSIDE_ROOM,),
    ),
    "L-92g": (
        "272953f75d8948c7ae1e304cda7e7891a7c72d32415ff67034fa0bc580bd690f",
        ("X:thiele_machine_math_spec:spec:desk-forever",),
    ),
    "X:thiele_machine_math_spec:spec:desk-rate": (
        "2dd185c425d038a755ff0533aad55fe6df7c4af4e0e5c859e6eea7581b35c357",
        (OUTSIDE_ROOM, "X:thiele_machine_math_spec:spec:desk-forever"),
    ),
    "X:thiele_machine_math_spec:spec:desk-threshold": (
        "5fd9ebe002824580e867334964402f5f169b445539781143e14b8ca792358370",
        ("X:thiele_machine_math_spec:spec:desk-rate",),
    ),
    "X:thiele_machine_math_spec:spec:desk-spectrum": (
        "55205171588c65515baaca2bb72ebd6e5d6e451ba5b190123a17d0280a9ef52b",
        ("X:thiele_machine_math_spec:spec:desk-threshold",),
    ),
    "X:thiele_machine_math_spec:spec:desk-degree": (
        "cae979713528250eae12c57c81a145e3fd16e53136276a55814f48a638eabd05",
        ("X:thiele_machine_math_spec:spec:desk-spectrum",),
    ),
    "X:thiele_machine_math_spec:spec:desk-pole": (
        "8377b3bf747ccc6fc4059b9ff1744b501f37186ff1cc6d35c56c2b262bc12010",
        ("X:thiele_machine_math_spec:spec:desk-degree",),
    ),
    "X:thiele_machine_math_spec:spec:desk-play": (
        "ca439972b47ce3ff3d2ab9e49318ef1ab711156ccc602df99f94047d1268e2e9",
        ("X:thiele_machine_math_spec:spec:desk-pole",),
    ),
    "L-92h": (
        "a58a9b111771ce78cf76f14f4b5918da6d0eee82a6ef29dd7f330411619633c9",
        ("X:thiele_machine_math_spec:spec:desk-rate",),
    ),
    "X:thiele_machine_math_spec:spec:desk-reserve": (
        "afe297d5423e745485250bfbb41440c2ae2107a02607c47339cf14e37bb79656",
        (OUTSIDE_ROOM, "X:thiele_machine_math_spec:spec:desk-forever"),
    ),
    "L-92i": (
        "417a6670b307fd6a7fe97059531e10233bc687b4f8c6cdb4174f10da701278fd",
        ("X:thiele_machine_math_spec:spec:desk-reserve",),
    ),
    "X:thiele_machine_math_spec:spec:desk-paths": (
        "f165e3c159ae657b67704b28e34fca3c41d92b17efc4158696e75d75a12c1cd9",
        (OUTSIDE_ROOM,),
    ),
    "L-92j": (
        "3dd3414305e3b2d42869cd85ca37aaf73a57a5f7be2ad8d6be8c5468c11caeea",
        ("X:thiele_machine_math_spec:spec:desk-paths",),
    ),
}


DESK_OBLIGATION_EVIDENCE = {
    **DESK_LIMIT_EVIDENCE,
    "research/frame/growth/review.tex": "6eeaecb2e57dacb34f95f6ac084445fffac81b87b63daeb3a55d724723ba4c81",
    "research/frame/growth/rate.md": "b2460d11cb6c516ab83cdfa9ad71dc0dc4029fda9a081176e428ebeeadd42c68",
    "research/frame/growth/two_wheel.md": "72f0f7ec58e9e06614010a716aaf6408956831fb4e577c64d208ece8ca22a281",
    "research/frame/TwoWheel.lean": "1744ad175e63b50085d88e685f9dd9ffa813be9598c636d4c3eba82a5e3ea80f",
    "research/frame/check_two_wheel.py": "1c830c104cb34174944c7cc30674ac48c84dc93f78cb6a941bc28098e123f731",
    "tests/test_two_wheel.py": "e67905d54840caef0e4a3bc303340913a382a1ece4883dda61567be4304f8a09",
    "research/frame/growth/prior/README.md": "f1a034cfd52e2e0d201001feba4234367eea54e726cfcf0d1d3d4bbbd28f207e",
    "research/frame/growth/prior/verify.py": "1ee382f2cf641a573288e73518e594a80ffd7ff03aa1015e7adb9c8fb7a77f0a",
    "research/frame/growth/prior/sources.json": "bad2dcf6fd53233cdda8b419c36bacaa9257003945d669e18432632e081d59b6",
    "tests/test_growth_prior.py": "9882433a2743326c24392f4b7e77fc8fa8759599cc8b7e0c7500d5fcac43b8d9",
}


ROOM_EVIDENCE = {
    **BUTTON_EVIDENCE,
    "research/frame/RoomBudget.v": "90ef9baadba9d4c12dc027bdd7d77369550553758f1060228f1ff99db4730495",
    "tests/test_room_budget.py": "c4981c6719531b3f8029f20bd856570e8ff84bc5f7afa4296dbcb124e79b4007",
    "tests/test_repeated_close.py": "9c5649e5ecd32a419c75bb375293b305b8fffd829caa2c04b12a06f618b9a999",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "monograph/figs/ch21-room.tex": "bec0c2cd006a5d8963e2c84196d9b6f2bfbd976d17a34bf04f00a2680df77fd4",
    "research/papers/sealed_dephasing.tex": "6d40fb02da074664901bc95724e81a75164218e9424f1e8446d0e87a557cf77c",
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
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/permitted_readings.tex": "10d9d9e182156f62fc86881d6b19774f2423ed1d2eef0604614302f152269aa8",
    "monograph/checks/ch23_what_a_run_computes.v": "f02dc7cee1506a18bcc95308f19ddb36db1a32a829a372000b51f102a7f5de93",
    "monograph/checks/ch23_what_a_run_computes.py": "893216b283f16cdd8a4fc7cdac64f78eab1c7566b93fd4098bcb8392ebdcb788",
    "research/frame/Observations.v": "f41933eb5d4655d6e5b79698a7b36a747eac09dcac0e27ad56998f7d372cf488",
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


TAPE_EVIDENCE = {
    **READING_EVIDENCE,
    **CUT_EVIDENCE,
    **BUTTON_EVIDENCE,
    "monograph/two_tape_views.tex": "8e178b6993f4fa4ca18a867bd4fb23250364a9b6fc980e9f287124cdd507921f",
    "monograph/representing_a_run.tex": "c89a7c43d0f6444180c01074120047798114350179c9a6a73420429a15d932fd",
    "coq/kernel/computability/README.md": "02597c5a88382c04753a65fb7c741e71171049c0c4460831074b04bbe224bf95",
    "research/frame/TapeViews.v": "1fd22c8316cba32cad2188e36f2c171f123a91c6518903cdd2639710d2f84775",
    "research/frame/check_tapes.py": "df4383e4a657d4af7c849be4c132e417289c96bbc33658b56d249ca119458f21",
    "tests/test_tape_views.py": "e973ed295304560f17f805508ad027c424a1cd037fa00f106b0d98d83335d11c",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "coq/kernel/foundation/ProperSubsumption.v": "3a1c2e6e211aefe25553555b0bea24668ad66f5cd6aad6db16057d9c82432205",
    "coq/kernel/nfi/ShadowLift.v": "0bff364aae4a154beafa7f65cb7d054d768e0951ca7d928b2e9acb7d391b6468",
    "coq/kernel/nfi/ShadowTuring.v": "47a78387c0dea4c4658d8093ef650d85dcf25366b23c1217395b6e8db8266460",
    "coq/kernel/nfi/TuringComplete.v": "cdad37362dd41ac1c4928dbb1470a0e35a1e2e87ad0ef0b72d3329d6e9c19f90",
    "coq/kernel/computability/WLang.v": "c6159d788542b506f5ec8f29b11e4da12123fbce904456c347f5da3c582e5fb1",
    "coq/kernel/computability/WLib.v": "3b515b3d929151f1ab08055093d64b797b3b7672dd89cf4016ee1c707a12a708",
    "coq/kernel/computability/WTuring.v": "7b9b2e9bb6a0c405debfa813d318430e6a796c15b77a9e91b4ee91ddff0a2f1d",
    "coq/kernel/computability/UInterp.v": "21533b8159d5ea4da187d21836ffc7c8f5e2d047df32bee53488e24e9a128ff6",
    "coq/kernel/computability/Universal.v": "5e88781cb9bb79e59ee3ed000bd52128f7210ca4c10bb6ac15704b86841f3e0a",
    "coq/kernel/computability/Converse.v": "26665312a549e0f7c66b855151decf6fdf29e31132440bbb6606620a4186238e",
    "coq/kernel/computability/Dialogue.v": "28a7cc61c43087e49c08edeffc040471d06cc819a735f8279d94800d9c62d57c",
    "coq/kernel/computability/TableClerk.v": "b9d937ebb9ee3607fbc696b193f51c187c4d8848522fccc0518d04a3272152ee",
}


GUARD_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "minimal/Representation.v": "cc9451b18e515123795984b3e0c75d9b0a29857979150952e3081261246260ce",
    "monograph/checks/ch16_four_doors.v": "67095721979171e71046a2570ae7c23044a42045e553f8936a615eb5b674a20a",
    "monograph/checks/ch16_reading_the_box.py": "889b7246bceb1809028d614c757af171a7f1b86b21d07bd1e437500c8b34f10c",
    "research/frame/GuardTraces.v": "81c084cbce64f190fd9a79547b8ea5c1c642154b75e9629ec296f4684a3e26cb",
    "tests/test_guard_traces.py": "3345fd30311765c73bed25f1421f85ff05471d9b73cb5f361a54c387f9e14c37",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


HISTORY_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "minimal/Representation.v": "cc9451b18e515123795984b3e0c75d9b0a29857979150952e3081261246260ce",
    "minimal/EditionCapacity.v": "cbce94e9b629881d9a8fa1ab6c9653417c6a1de1c5dde0dbca6a3a862deac88e",
    "minimal/SliceCore.v": "95cc7bfffdbf22c1f3c141de9cd4092ed72b797fa1879778f870617022a8ca5c",
    "minimal/CompleteHost.v": "b79e93f1c77e2354a5ae40d9b69eb994b275ec123ff7619744db334fd72941fd",
    "minimal/SlicedEstablishment.v": "940db3b44678860ceb0547172826080c86993bd91acc554f46079e7a203698ed",
    "monograph/checks/ch08_check_then_raise.v": "f86c13c8ba04925c26336d1e5292e17a61dacaddab984067fab1fdbaa60976ff",
    "monograph/checks/ch08_established.py": "9da669eeaaf9e39ee71f0266b462951227f14d6751509f852534f246d14188f0",
    "research/frame/CheckHistory.v": "3d9138ca574cfcc2ec1727f3410da24f09b13a54a8558fce83967fd3567fe116",
    "research/frame/check_history.py": "8c9ca1476290e4def446bdb0b93a4e4241a1b79729ecec0d740a250ee1210879",
    "tests/test_history_scope.py": "1f28330a71e4459f18e456b91fb5091ef7d556c024ff7f12afec9340ddf8cd6b",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


HANDOFF_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/checks/ch00_the_point.v": "7a55cf185da03d9a2c31a33f79ee52b340258ae1fd15f12bd1c0ec6e8245d317",
    "monograph/checks/ch16_the_next_level.v": "bd452b2fabb4e382f13a21f9720099c1fd0ae4f1ede179929ffd8bc545121555",
    "monograph/checks/ch16_reusable_drawer.v": "e4a9b45476ebc22713e673156f0a94dbce48ad23305142875d76a0753087f758",
    "monograph/checks/ch16_drawer_halting.v": "366ca96256207fa4107f0b6135aa3b7460443f4a9926a7864cd67b2679863029",
    "monograph/checks/ch16_reusable_drawer.py": "4e1bb6d501a68002247cf519d8fa84b1114f1a5f90628d7f242a0cf0e97cf19b",
    "monograph/point_at_handoff.tex": "301feba309fac98422c637545813d70d80865b6bcbc9046aba2f955fa3635afb",
    "research/frame/CheckAndKeep.v": "2ea3fe2d4f58f97015cabcb4a3df65d2a042b2aca4bf44ec68ae718d56394826",
    "research/frame/DrawerLimit.v": "acf0ec48bd494d7805e8efe48d54086d045fe4f2b4ed98ac880dc4eddb6d43d0",
    "research/frame/check_handoff.py": "5bb7c4d4851366db37e4ab97bdd4933e69b3ba1dfa90a32a0332d586704f6a6c",
    "tests/test_handoff_scope.py": "10062fbf63a7512d245da0efd0cc028c24c01960783e3e1b090fe3cf0fda8941",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


SINK_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/uncomputation/decomposition/graphs/Sink.v": "f01887a5b09a2156c487bd31f600967a4d50f31b6cadc2a3355f6ca89b3baae3",
    "research/uncomputation/decomposition/graphs/SinkRules.v": "e415a154f38688d4572bc4335ccbc48b95452a6282c7f65967597f55546b2bcb",
    "research/uncomputation/decomposition/graphs/OutsideInput.v": "51007a4abdc817a7d1031e785b60a0a18e0f557883d3a1a35314de54b5ff7584",
    "research/uncomputation/decomposition/graphs/check_sink.py": "32bbf7c916d9a0b83439c39c85fd8f453dd0fcb83f4adc09d7e2aefb0d7fc040",
    "research/uncomputation/decomposition.md": "447a3f1cd9d70ee9993541fe17e3758328d15949da5832fe8847af41d4c723ab",
    "monograph/settle_and_return.tex": "fca517d24ef29cb41575aab2cf07e83360dcdc968a060ad98b619ca2057173c8",
    "tests/test_sink.py": "3f7445541b8507a9bfb3c801fa0709973fb0e653d677ac9e59c69a295834c603",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


PACE_EVIDENCE = {
    **SINK_EVIDENCE,
    "research/uncomputation/decomposition/pace/ChainPace.v": "8b718b2484787e17a9d9be7c7325fe440120b714dad48968c57f328b8f5c44e8",
    "research/uncomputation/decomposition/pace/Deadline.v": "90384e0efb2c543fb8b2e8a60a745f1bf8b06a4c08ba6dc2a35d58d9d4ed1b65",
    "research/uncomputation/decomposition/pace/Inside.v": "b3aff5f69194e194b518f97a167ad9e7dcea80f465127fc8569b88025b0363b6",
    "research/uncomputation/decomposition/pace/check_pace.py": "8105c8ea86b3dca7fd1912b2ae5adff94cf5bef3b49206cb9e5e49c7ff384ca8",
    "research/uncomputation/decomposition/ch22_settle.v": "9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "monograph/checks/ch22_toll.py": "f96685ab77e772ddda06990bc44acfe09ba8a845bb06dd55e3a3f1206dd17796",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "research/uncomputation/decomposition/verify_E_proof.py": "94587077bad67a3828d78da726f9a240ee22d01e2d2b776cef4c4dfa35c5c2be",
    "research/uncomputation/decomposition/strip_search.cpp": "b17b34395bbf483840c8d4ec03f87d95d24df95a0f65de0ce9ec2bbb26c3298b",
    "research/uncomputation/algebraic/chains/strip.py": "6424d4e9f85fc584d84b9c9b5d27ed7857a3a1def97bb079116e7918013704b5",
}


# Register a dedicated verifier with the reviewed content, never a status bit.
TREE_EVIDENCE = {
    **PACE_EVIDENCE,
    "research/uncomputation/decomposition/TreeHome.v": "6146845f70e410f83f816fd5ce62c869f674c790ed5309b7e029748dd48cf3b9",
    "research/uncomputation/decomposition/TreePrices.v": "3d879dceba738447b60dcc2b26d12951ad567d0d08b6aaea4fb10d172d3c4fc7",
    "research/uncomputation/decomposition/check_tree.py": "446a260ee4b242f484adf05c1a9caf2a94d0e1c04cf74f0d2a292252469e625c",
    "research/uncomputation/decomposition/tree_return.py": "1cce1495ff042b1faefb9f461286ff27942e97193cbd6f497582eeaa3906cb02",
    "research/uncomputation/decomposition/tree_stack_return.py": "96b9c226c9d88f68e2c7b23643ce168fe3d51db84fdb3ca66daf0cd543b50927",
    "research/uncomputation/decomposition/strip_return.cpp": "337a26ecdf6d6886075a9f87ebbfc7edc95c8c22f3612ae64886d55af7ec5325",
    "research/uncomputation/decomposition/stem/diagram.py": "7c07c5344e9739379df983ed92195695da2396f897f07cf710dd62a1d0446636",
    "research/uncomputation/decomposition/stem/Anchor.v": "d4c1bed7bb71e8c082e106604b643fa0896805bcc483582b127dfeda1dbfc28e",
    "research/uncomputation/decomposition/stem/Bridge.v": "73eb97c20670e6b41c602fb4d438ac7074d0cbc453e9d53cf386456d0486df98",
    "research/uncomputation/decomposition/stem/Checks.v": "02b17bb23099ac54eead209fab1bce1af6591d943fae553b6db2c8a4da332255",
    "research/uncomputation/decomposition/stem/Cut.v": "7089343056ff841db322b6508052d3234d0dabcb07104206099a7834804cceb7",
    "research/uncomputation/decomposition/stem/Double.v": "49b148ab01b7b8feb4485b568f52047b257224344eb64f2b4ac278267a843a32",
    "research/uncomputation/decomposition/stem/FirstJump.v": "3241bd24a9d96b9d5ade9b5a04dcb256f1f6097be9eecac444e1321032abb39e",
    "research/uncomputation/decomposition/stem/Five.v": "d6ac360f73683d061aec4d829d19f3ad3d65a0d4d1b6ab08d9b29a2c0440439b",
    "research/uncomputation/decomposition/stem/Footprint.v": "b6fa1e620818f0767dd108aeab3c8a8631a378905c266a07e54b646ea3a219bb",
    "research/uncomputation/decomposition/stem/Jump.v": "8f6702272470cc7143038cb9d5e62d5724fa63d572f44da3868bcc679291834c",
    "research/uncomputation/decomposition/stem/Layout.v": "ab1577396038ae00a1bdaddc072bd9e4fc2be5a5bffaf3d696813bc21a4a525a",
    "research/uncomputation/decomposition/stem/LongBoard.v": "54c8335ac8e26d9931f95a9be0021205209199ddbbc483c5a63a42dba2a3eadf",
    "research/uncomputation/decomposition/stem/LongLayout.v": "1b15eddbce7342e3206e4db239c7afc612f6b83268c3a80673730f1efb363037",
    "research/uncomputation/decomposition/stem/Mixed.v": "714d86e6cd771e1048dddbba79a67ae09c84b2db2cabf1ee1c06446500f0ae2f",
    "research/uncomputation/decomposition/stem/Projection.v": "fce99a7fcb7721cc3e354b997e7deeac70fb3e0f6d3559cb67551ff0a919a88a",
    "research/uncomputation/decomposition/stem/Release.v": "a101ec7ea9c36a7c5c2cdbafd934a68ba1d9460f796a4396eb34cd5291644d43",
    "research/uncomputation/decomposition/stem/Residue.v": "d06a38b9bf9001a48ffe68825646c6f3ba9dd1e2606dea95ca3820194c94438c",
    "research/uncomputation/decomposition/stem/Retained.v": "1400e547eb408ad69fc828f2ce2987037f9c6a0d48c3c9fc793ef7c568372cd0",
    "research/uncomputation/decomposition/stem/Second.v": "58635a4b73f4b37841f51dfdd0e7a28b749824068e8ee9d390e157d579abe894",
    "research/uncomputation/decomposition/stem/Shared.v": "6f5afa6f2eeeacdcbf0c1c42e5531ae1749ff8dc6bcfa10684bb058b48a9d8f8",
    "research/uncomputation/decomposition/stem/Signals.v": "ab75eee567a0a26be1bb96c15f7ffb72e0023352450b7bee605e9258e2eda0ee",
    "research/uncomputation/decomposition/stem/StemBoard.v": "4656b1bf69d8ba81862c1070d156523e7344b6521c3e522f1d17359ef2d37539",
    "research/uncomputation/decomposition/stem/StemProof.v": "bac013582b84fc88a60aba591a19caf5bcee1b64b452873505fd7366165514ac",
    "research/uncomputation/decomposition/stem/StepProof.v": "1f3e827448abebe6885f55609835354ff24ebb47226f492d814bb1ebd4d066cc",
    "research/uncomputation/decomposition/stem/StripLock.v": "18cbf77ddcbc9c63f2ba3ddece0898057e85f18f7c1df54bf0d6b2bbe8bfca57",
    "research/uncomputation/decomposition/stem/Track.v": "7e02a9a6fa0432a1522e6c4df2ccbf2cfe13378626c8cb95f131134c6c1d2ea8",
    "research/uncomputation/decomposition/stem/TreeLaw.v": "082f136f509b9289574f9623d9d2bdb7404dff432f7dd987ff21472df03e4d9a",
    "research/uncomputation/decomposition/stem/Unfold.v": "3387f6287806b6026e9f65acaad6c2daa037153030c5ed34c3b4d7f1a38fb535",
    "monograph/tree_home.tex": "720b23385ded5b4b5a68041125da854d1d006b542ccdd172f9cf88ec73772711",
    "monograph/tree_room.tex": "377cd589caa5cbfd674e951782476c547a4f08f22477f64ec2972de716ae344d",
    "tests/test_tree_home.py": "9e6ea96be5e8a7d0a3f9b16ed109fcb4a3a928a89b5059866cd90b6aff003793",
    "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
    "monograph/checks/certificates/stem_31.rows.xz": "ec9b132baf6a7b2761783961e95da20a89352954fa05d7e83a95e8aebf589826",
    "monograph/checks/certificates/stem_47.rows.xz": "42cb2ac01d69b53a8ca28ed8d81cfc26e123db7f578f09ddfcdf12ad6bdcd1c4",
    "research/uncomputation/decomposition/stem/BackCut.v": "fae95be501dc83303f24ac07f758b4c8182b6f813b5c9f50df76a164f7d13d76",
    "research/uncomputation/decomposition/stem/CleanFloor.v": "508a8f3c6cd20a60799a3eb62b4f3f6b58b1d8e211ae8b947122fb03a0eaec8b",
    "research/uncomputation/decomposition/stem/ForwardCut.v": "c1b87ccf0b8e12bb83833b37a552b0eb6ce166a2036d421fe0e2f063e92af510",
    "research/uncomputation/decomposition/stem/LastPeak.v": "ecda0be6d1ecb9e4f73bdc63eb1988361a821e4cab59d020773b9d47a4fc3c97",
    "research/uncomputation/decomposition/stem/PriceCut.v": "811a8eac77f2ff08e4f577d4a4803e78358542ca75b859bd36e42e43deb80797",
    "research/uncomputation/decomposition/stem/ReturnEnd.v": "6c7248a01b29976e5f8a57feea5ed53b4f0d02dccbeebda4734e22342f2fe43c",
    "research/uncomputation/decomposition/stem/ReturnGap.v": "a4dd6ca104c9c6d9fee8a78db900933502bc942098fdaf72c538d56381e8dbc7",
    "research/uncomputation/decomposition/stem/Stranded.v": "01f5f4eb46d7a27b5eb20029c877ed53323613b49daee7926c0686e5594baaaa",
    "research/uncomputation/decomposition/stem/TripCut.v": "ad17f6c4716e6ec22694ac93a2bf1ec13dc5e8faa9914992d183655db3e3852d",
    "research/uncomputation/decomposition/stem/TwoHome.v": "4ce59518e177fb944b2109d978d036c3c4b1d90af89d18307b58b03765420df4",
    "research/uncomputation/decomposition/higher/High.v": "d7c44c0ce887b6fc3ee52854a627520aa61f8a37379d14ba33451dde889219c1",
    "research/uncomputation/decomposition/higher/TallCut.v": "f84de47eb7ba0bdb23366e1bd03aedd7a0a0ecc77001a77bd7a7ac0f6242aa14",
    "research/uncomputation/decomposition/higher/TallGuard.v": "18e6c899669fbc60f383a38495b4445ea2b5f096fbb8f231aa130242d752e1a7",
    "research/uncomputation/decomposition/higher/TallLimit.v": "2d1ee2eb2525eb7a1c1092cadd61c9161139e91759e3bd0bbfd20a4ef2b6eb6a",
    "research/uncomputation/decomposition/higher/TallTrip.v": "f29abf81b8937541a4226947ece757ec9a66bf09a23bbf65e24ecf629643f2b7",
    "research/uncomputation/decomposition/higher/BridgeSix.v": "e77b11f8a93bbbfb524283a301ccd09b89331d3e5ebf7a44e23e945bcfe29806",
    "research/uncomputation/decomposition/higher/Carry.v": "c959400c0cba11c28ae65053c9b8ffdf29f14310c36d0d1b8366e483bce42072",
    "research/uncomputation/decomposition/higher/Ending.v": "cebfc589130f0a1d88c4e416c2528c4908f001fd419af9df44ed61fd56e6730e",
    "research/uncomputation/decomposition/higher/LastPayment.v": "a30a7c4e748144ef89116b143d198563c6030b2bd2b067f0393c48d416f7aba6",
    "research/uncomputation/decomposition/higher/NoWaste.v": "8b592836144232dd2d780bcba969473cdf38b6b0fc4e61ccdc5143e81f419abe",
    "research/uncomputation/decomposition/higher/Restart.v": "11cca42be64a560dca384c07650bd0ca3d40522579cdaf697c146477f986dc69",
    "research/uncomputation/decomposition/higher/Rule.v": "33dbdfed8f8c7ce7c5e73d4659284605338bb9e077714a694a50a252a1206d66",
    "research/uncomputation/decomposition/higher/SixForward.v": "23364753245e1be967a844e65a31d301244fc6789b0078929a3af9bb2d099e9a",
    "research/uncomputation/decomposition/higher/SixLaw.v": "e9f1ba712322e78295b081b39a8ef4dcf6417c6c3269bc0913a49dd298bf6281",
    "research/uncomputation/decomposition/higher/TallReturn.v": "ef3de6b185ac3918602ad46a685cb40a8990f6729f8432185b744e88b3158280",
    "research/uncomputation/decomposition/higher/ThirdCheck.v": "49ed50ba062d9d4fd2eac16738d774de3c32ba52899105b321e5b44c139287dd",
    "research/uncomputation/decomposition/higher/Thrift.v": "095a8245272533ccc1f217a2305533f34fa734e6887087659f3287d9fc266b30",
    "research/uncomputation/decomposition/higher/free_strip.py": "6f299b4a0428189c99ae12da474c7bcb4e17d68c05e28daf02ff1a4f3aad09a6",
    "research/uncomputation/decomposition/higher/README.md": "8ca3e821cc1c23923995f90af6c9a9739f375477da0b4da11ba7e70c196f3041",
}


SITE_EVIDENCE = {
    "monograph/dephasing_resolvent.tex": "8b1a26a3ee3ff71ef7efb02bd62fedc2d103f56bd6a319c50e810cb9b22a92e3",
    "research/frame/Bend.lean": "8b9d520f000dcce216aa6d77cd1922ce65b6964cd3f745da938728b8f1ed3399",
    "research/frame/Arc.lean": "07f0dceedd46e3bb19433887af445bde142af6c5f0146ff6bbf67ccc7e52fb5c",
    "research/frame/Shape.lean": "2de16d02de581d516230c54b795a185b340aa9b80a05cbc6435f6cad25af6d41",
    "research/frame/Edge.lean": "5441aa39975fade9216353e4f6f73802e3f605379a756b1836c3912a93156b18",
    "research/frame/Site.lean": "c6259ac2a1da4282e2e49df94b669ef1d3cf93f367190918611c734e806676f3",
}


SEALED_PAPER = {
    **ROOM_EVIDENCE,
    **SITE_EVIDENCE,
    "research/frame/Linked.lean": "9b40549c0c4fe752d6deab341e6bfaac6b6e6d64ff6b49d2b1961a989ef87f30",
    "research/frame/check_two_budgets.py": "2e9511b18426cc23c257dcd50b9fc8cba2262734d39531798395b3426c98707e",
    "monograph/checks/lean/README.md": "67ee11e47d531766a5bc7cf13c4e7853c8e658b0f05d1567e7ce793fd1e655c4",
    "tests/test_sealed_paper.py": "8d5b203d16af400092c79a181d48ef288bae8c127782455cc7a6c57ac6e58ea3",
    "tests/test_phase_lifetime.py": "f9a2dded57d5cbb93c73df304126794f1f5e8dc3a82b4b5cb33c8b4b61e0146e",
}


RESET_EVIDENCE = {
    **WRITTEN,
    **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
    "monograph/checks/lean/README.md": "67ee11e47d531766a5bc7cf13c4e7853c8e658b0f05d1567e7ce793fd1e655c4",
    "minimal/HeatOrRoom.v": "c97aa60276873141b7c91d6d189f1bfc435607734943eda90a4f99f0f757f106",
    "monograph/checks/ch21_room.v": "6b1a9bc51c208f5e115f56f5ae9265924b6f92aff189b8770c161b58062acf22",
    "monograph/figs/ch21-seven.tex": "26188bd3da6b81b4d886b3cfc4baadc096715ed3f1ef38443d8d6b62c012df23",
    "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
    "research/frame/Seats.lean": "4cc6f826cbdc92d33817fdf9dd11223abbcccb9e9031b8a04a9bb8e752e93dc8",
    "research/frame/check_seats.py": "3191caade110b25789653e37747577057cc99fa21a2b360b49f8cd1c03d2061f",
    "tests/test_reset_places.py": "ac561e96f0beef7513c0adf2a126afde194deb525ba99809b7476df07fef84b3",
    "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}


CHAIR_EVIDENCE = {
    **WRITTEN,
    **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
    "research/frame/Chairs.lean": "5fb4c94307e98351bed1a71879a458e9169dbc9fa49012d056b830eaa36116d1",
    "research/frame/check_chairs.py": "d0af89e878d8b9badf5999b457e8828715f890bc2fcc565fb12cf525c6a9ae65",
    "tests/test_chairs.py": "656d392eb142e923cbc37af2b2566384932c1a80e4ab7c825cfa6e4852930f5c",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
    "minimal/NoisyChairs.v": "b0c57b5153925d8353f0895ceb4e8dabb94a1f6bc5a56e52792a2c39ce3afa3a",
    "minimal/QuantumChairs.v": "c7300032c2d2e11e89df1e8ff0eb0daaa5b627172b859e151d0a4414d51ed431",
    "minimal/GibbsGap.v": "428655fc5b30824ed6f824d40d38bfe8f9b403a16032fb931d3d53bee7def1ab",
    "monograph/figs/ch21-table.tex": "3d1be6223f39f77dd8ac65184b0e099a07d7255671b5c5429b51f0f99e24b6a5",
    "monograph/figs/ch21-sheet.tex": "156ce1ac62639722ab80754bb46bb114d1bea25629ac123cb2147f6a879eaf3d",
    "monograph/checks/lean/README.md": "67ee11e47d531766a5bc7cf13c4e7853c8e658b0f05d1567e7ce793fd1e655c4",
}


PHASE_COMMON = {
    **WRITTEN,
    **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
    "monograph/phase_lifetime.tex": "b90d4289e023d855769e32f1c5be54e82d68033267b9b96eddb1da4b24301ac6",
    "research/frame/check_two_budgets.py": "2e9511b18426cc23c257dcd50b9fc8cba2262734d39531798395b3426c98707e",
    "tests/test_phase_lifetime.py": "f9a2dded57d5cbb93c73df304126794f1f5e8dc3a82b4b5cb33c8b4b61e0146e",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "research/frame/Spill.lean": "c0aa0b8121608edf26ff216fa6de4f2092f7f046c22a4d6a4ed6b02dc9251d14",
    "research/frame/PairTest.lean": "39ba0bcd307097868e1cd7cd478a6de66c3e0db1e8b6ae6d4d3bf6bd4d31449f",
}


PHASE_CUT = {
    **PHASE_COMMON,
    "research/frame/Labels.lean": "baf36f9fbc753a06b6ad7015b969c433a7ed5e69a806425f60188784fefc6128",
    "research/frame/Events.lean": "7db6ce4fbfbba5313e4ad59e9a7c90590164604808124cffe50e85d4499b73a8",
    "research/frame/TwoBudgets.lean": "47b6553e0634a1dfcd3d009623ff3e6f3d16d367399628738a65e281dfd4ef02",
    "research/frame/Joined.lean": "c06ce860c4c312d9bcecb10c33b265d65ade08cb048082fef62d833e30ba9d30",
    "research/frame/Parallel.lean": "e6900c552c793d82dc7b9aef474b99d5562fc8c54cb461b2361d97e711c64946",
    "research/frame/Cut.lean": "e18ac8501cdc539c6296d539d1f7f687f9bef82bddc1b1cee605e39145f4eafd",
    "research/frame/Margin.lean": "d3c82f454262c1db05e1d516a166cb6f612cb7adde3c707415a4a58cebd196b6",
    "research/frame/Blend.lean": "fb53f2f0269be1360645a33c1d385c66aaafb239c9344c5c95bef13111d29231",
    "research/frame/Fresh.lean": "a5cf5949a0d33d2e10fb1a64735666b175a785fea1934d1b917d95d8354229e0",
    **SITE_EVIDENCE,
    "research/frame/Charge.lean": "f948dcf05ee0b6049da5cd4cd782e61cdd176e793aed20163af9cf59ed99ca9a",
}


PHASE_CODE = {
    **PHASE_COMMON,
    "research/frame/Majority.lean": "adc02de40ec74671b96f58711ab0d85f672f21f0f18e826343c17f2d83d43035",
    "research/frame/Vote.lean": "ecf2eb833e202c5f663e9795d31c3bc953946ef0960ada1181996032679c580c",
    "research/frame/Bank.lean": "1e64f66f4995fdbab442844b74bbdbf7da8ff3a51168bd0375ee28083d4d07c7",
    "research/frame/Move.lean": "c7e1f787b550c477c6aa9b285bcf0a18e881a8c81bed9192cd63ad74e2f38772",
    "research/frame/Store.lean": "4a78ab463a66a8fa6218b094f91d80949ef39c8225b1c6d4a576fa57ab75e24c",
    "research/frame/Round.lean": "5f7a1a2f326f6a33922d240cabf076199568cba7ee7554ee1ee194633d493c0c",
    "research/frame/Guarantee.lean": "d0b3cd56b99adb90156e5e5014f069e1660aac8e6be133a24eb1fc845b7452bb",
    "research/frame/Attain.lean": "fb8191b77fde6b108119359430073be9bdee662d66e516a778c12bcf68ba5396",
}


LIFETIME_EVIDENCE = {
    **PHASE_CUT,
    **PHASE_CODE,
    "research/frame/phase_orbits.md": "335824e55a270aad2b608d9c80256fdba069dbdded623355aafd103df6ace5c8",
    "tests/test_phase_orbits.py": "c7571c8d77ce87a266e5bf321202260b3cc6d22af2db6ae0709a395a0fc60c27",
    "research/frame/Linked.lean": "9b40549c0c4fe752d6deab341e6bfaac6b6e6d64ff6b49d2b1961a989ef87f30",
    "research/frame/Secant.lean": "ef355f84438270fa677ad9c2718df736fcb331289bbc2ee590a7c20db98e92dd",
    "research/frame/Squeeze.lean": "c0a79c542fbf1c82dcf1a0a1deea5a016560d74ea8d41e3a57f77c5ccf51d097",
    "research/frame/Tilt.lean": "e3881dbd661030a9b4dbbb5de0f58c6605eabf3b48cd383cd3897ecce7095ee7",
    "research/frame/Dial.lean": "c097fcea2837bd34fa367bbd919583572cb6298238f80a881fb4db1754149ee1",
    "research/frame/Compare.lean": "00d5c8dbcfb794512b3d2a35a7af7205a99630f01a3e59f82c556ecef87eafc2",
    "research/frame/Probe.lean": "f365b7dc6a0e2bfca979dcde0578106f41af84ecef5621de8bfdf78f33555851",
    "research/frame/Positive.lean": "450e4aafba87ebf8c29c0ce504260e5f56b5d32a7bb3db434c1aeb8e34e48f53",
    "research/frame/Smooth.lean": "ca2da53b8302a93eef27d71ddc949b0ca7284919329dbc206302525826786e7e",
    "research/frame/Uniform.lean": "7eeaa407e2af66de8c3fc8afb04c0096dd9e75a980a0cc700d00ad8f8c54f532",
    "research/frame/Lifetime.lean": "f55ea744f1b7fe72c265f5c10dcc1476f0459514a40e7ef28df41cf16f8b5753",
}


REFILL_EVIDENCE = {
    **LIFETIME_EVIDENCE,
    "research/frame/Refill.lean": "43c3658f654efbffdbe0549bbfc6901176a24a85a017f1acec019b5fa2817cd4",
    "research/frame/Delivery.lean": "395add5419252186e69cddefa428ec81b61adba11bb8dfa4d460f64a4409e024",
    "research/frame/NoteRoom.lean": "c7ccdababbd06a79e046559f26ec07d297777bd36d94c472adc669b9eff02ad9",
    "research/frame/NoteSwap.lean": "91fcb6b56f4d907218685709e40766c92645aceb9171226b36dd9c7bcb3fc484",
    "research/frame/NextVote.lean": "042b08a8c34fe701fc4ed2bffc7d16984476113c0a82cb5c7be80bfe68898181",
    "research/frame/OneReset.lean": "b78251b67a9446179e399dc606e0959fc55857c79ab305d136dc0444e2c44535",
    "research/frame/NoteWire.lean": "ac3071226b172a03f9d86278739865dddd43273b57e0045e63f946143b61bb68",
    "research/frame/ClearNote.lean": "285b9ecb8d1fb7f2eefb519cd4c1f6c867b715df24d9e538a84836e44754233f",
    "research/frame/SaveNote.lean": "b45ee3778101b5391695fd74a2e0159cf9b2a0210610fb223a70f68bc6b28149",
    "research/frame/RefillRun.lean": "177123aa49d9faba60bd22a55c9684564b5ce74587474aa53cf73957214919e5",
    "research/frame/Length.lean": "5defe9748f0c3361cb42676f8eb4d20b71b87abee412513a44a15e63fc08de03",
    "research/frame/RefillSize.lean": "f754ab12f57307f5a5f15527df8cc3a4292a99c287fcfa29401ef4c80b252a1c",
    "monograph/phase_refill.tex": "24e25cd4cb5d9a95945407b8852669e255d5bd82a37a16bbac1c5531e4a9a9a1",
    "research/frame/check_refill.py": "dc22f4db7b13a595385ec6f50c77e8dea9cc8b237075eb20d6cd6c021c8e4faf",
    "research/frame/refill.md": "5459f5cbfaa061224c3a7626685e2ee6bf8ba461ad08c56b07f0f4821ac29178",
    "tests/test_phase_refill.py": "45f6aebcefc2780b148052005837b30871e8ce41b2856bb86da2c606da39bb9d",
}


MIRROR_EVIDENCE = {
    **LIFETIME_EVIDENCE,
    "tests/test_card_record.py": "9504a04ba76e4b4418f151f289b8de1078d0fe4637f116dc36a443637e038162",
    "research/frame/Mask.lean": "4e04b785af807502956972196c0d4f3a8fe923c50172ade5d396df49d54a35f0",
    "research/frame/Alphabet.lean": "170a4f21c31dafb30fd870b06e5d6234758bb70f76a90565db00b0cb323ff2ad",
    "research/frame/Shortage.lean": "f4fd01e71629e0e54e58b3babacc04c8e69c61e973744ec327852f69490e09c2",
    "research/frame/Watch.lean": "662ade08daee01e74b079478bb80432663c3333eedf915207f6a908e7cca47ab",
    "research/frame/Words.lean": "96db04f4792e9929c1f57fc1b6174922170877bd160ba15690a250858b5fc11e",
    "research/frame/Rivals.lean": "fac956a4707fcdf351ed02fafc9199d25e50110417f4e2c00eba536fd1c0db42",
    "research/frame/Leak.lean": "d3bd1899412bfe3f87a2f6ae6708d487bdd7666719103c2088fad4e63058e627",
    "research/frame/Record.lean": "26ec3647da351892e95373b82b4a3de847aef3fe69d84bee51e8c81a081b3795",
    "research/frame/Axes.lean": "aaf2e07967ace1e487a04c45c69c184b44c521e28596d895bddee2eb7d3e4a95",
    "research/frame/Reflect.lean": "5c76b5ae43ab86c1788fe81bed4a58452e3383dcef2792addce9cfe351eb8958",
    "research/frame/Series.lean": "bff76ef6fc47e550218d99b88d67a7e8f4c1f6323447ceaea1733b6bc854eef5",
    "research/frame/Fixed.lean": "629ba2382e8802603fc1bc93c57df2334c51a0f3c4bd0480f4b78cc187eb710a",
    "research/frame/Cost.lean": "eebf852f3520feaf2d471b6d85ae7076ccba0c7605ad3bddb01a2ecccbcd7278",
    "research/frame/Transfer.lean": "2c09c40e3b905e570b7cf21a28492e0092f35c523571d9fb5b4a0398497cc947",
}


ORBIT_EVIDENCE = {
    **LIFETIME_EVIDENCE,
    "monograph/phase_orbit.tex": "fd8c0bdc6831b66b47b6cb224f154945ee0e0926772f946286d7ac97c9623bb3",
    "research/frame/OrbitClock.lean": "cca03dc268b5d72a5ab2a8bd0faf0e98482c2e229eed02ba4476665762dde2a6",
    "research/frame/OrbitCoins.lean": "366bb654d5597592233e7a4cf8341af5e2e033124e9d33e5bdf487c6b73e0a96",
    "research/frame/OrbitDrawers.lean": "e717387e1daf19aeaab37f93cd2856ef5fdfd8e95c48df01aa8d511ea7e017a6",
    "research/frame/OrbitException.lean": "955cbc04cf567f97adaa4f21d91e40f5e2ef135403be5acfd522105825c42d2a",
    "research/frame/OrbitPairs.lean": "201beb76f6fafaaca1207e37e0f168d17813c0b89e05831a0283def58058626f",
    "research/frame/OrbitPiles.lean": "7a4a33ab964584426a87f530ce4ee0ec0be7ff9efdae6287672a8f4e04ebe7c9",
    "research/frame/OrbitReadings.lean": "c98c3ff3757439d43b6c0bfc9390c0a74d63808fd61766088734e49d8341e9e9",
    "research/frame/OrbitReserve.lean": "94890373c485d2dddff602744f97847a639f97998ec708d945fe8631f0d645cf",
    "research/frame/OrbitSigns.lean": "5f3748ae59b69f166a24c87e489a8fc88aebafc4d427e82831ecbcb9a64d6674",
    "research/frame/OrbitSpaces.lean": "8a0f45acdc40bcb172c7774d97dbd911201193441f19a7813769eeb79d7db911",
    "research/frame/OrbitVote.lean": "7f75ce021e7f9c5834016dba9d2585a7f413d578717c61d2923ca18e36534592",
    "research/frame/OrbitWeights.lean": "d4edc5602270689c072589963613cb16ae7e3d17afb6ab9bad39d330dcdc2ae3",
    "research/frame/OrbitWords.lean": "9c6d635009ce2d749e6825d3329ed2b1df194e0033342e0cb5f7cf7aedbb4d70",
    "research/frame/TwoWires.lean": "f0433611d1046660f1b0930c3b5ec69869565e08bc5936b5f8fd1390e1c6eb8b",
    "research/frame/check_orbits.py": "f7ba1a75d3a90a83775620da922135c1038d6fd30079f34fd5f3e5499e14f013",
    "research/frame/orbit_replay.md": "86c4280d840f031852c6d8fadd50c0b8f03222e5fdc55d6b7780636db0b0a02a",
    "tests/test_orbit_cards.py": "2aa1898e59b17551109ad22579979c92039956165d21248ecce95ce9b1df0178",
}


MASKS_EVIDENCE = {
    **WRITTEN,
    "research/frame/MaskCap.lean": "87e6b365bf62d8a286dfecbad5820ded40610898bcf28d21863a603337732fc5",
    "research/frame/MaskRound.lean": "ba009ba5c6883cb724be1a4993479ae80b868d6529d83c380190415df0789ab2",
    "research/frame/MaskBlock.lean": "1cd1625eb0ea221d3fac1193930051b2771e4af7f88d70a4e7c087cda691cee2",
    "research/frame/MaskCount.lean": "92575371ddfb924f30cb34530017e47b63b3f6ca478dfe9ff7eb639866d776f1",
    "research/frame/MaskSteps.lean": "eb369ca56f482fd023e1cdc3c93d6020b2f93e635adf15dd540b274e819fe588",
    "research/frame/Exchange.lean": "7a7aa474004d901884ecaa345febf9f75e2c0b4a7998b20708a71d198e1924c9",
    "research/frame/Parity.lean": "b9c512374e68db746ae0b2ca0594d17992dac16660a78600513cf4674fbfae08",
    "research/frame/MaskDecision.lean": "e2a69a43e86f6a9bea09426c47c23aa2035933e0cd530dd01b75fb0a45407577",
    "research/frame/MaskIntegers.lean": "66da9e481fb48aa237497014db51a222a14405462e54f04117d42a8c817444e9",
    "research/frame/MaskPadding.lean": "d7aec70952e4137c23aabe356db672e9152ec0642c1c58d7da2fe312348ffe1d",
    "research/frame/MaskNumbers.lean": "86b143cdf2fb0a735d8bd48fa8fc0e9acbc13c9cc8d7405559408b41e8b72969",
    "research/frame/MaskCards.lean": "9859099f11aed6c8cde645a19c57390aa21bbdb5bb5523e9e2df17f14e2b2595",
    "research/frame/Million.lean": "6c5ff64b2024e1d56d461ac5012c1d7455fe6b9d3013c1810a23f9b93dfc9e3b",
    "monograph/mask_budget.tex": "050a62e5b099f3f3f8bf006ee759d9f19e893532d4f948ea9e861f0dba1525c2",
    "research/frame/mask_budget.md": "0e412f13ad9d188b7acfe60c09d04559caa4f0ec121f7df06f696ae2fdf531f7",
    "research/frame/check_masks.py": "e0c15401d5f61b8384fa3aa08a1e16086de949562f7ad0ed4b779d7a6de6ce0e",
    "tests/test_mask_budget.py": "5dbe35db12b0c6debaefd3f1f78b0349f0378ee113dd35043ccd61455c2c504e",
}

CARD_PAIR_EVIDENCE = {
    **WRITTEN,
    "research/frame/DropLast.lean": "ab4fd457eb598aae6f2aa93a6517c8a295a96124f71f6a48d819d36ec831bca0",
    "research/frame/CardExact.lean": "528adff72971b963baff6ef946dbfe28fcf2eeec59a166288258f5f0b6cebe1b",
    "research/frame/ReaderMemory.lean": "32ac58a29682cf95fdcfb34f47896775ccf4af4f01d322324a757d64eeeb4ef0",
    "research/frame/Bill.lean": "94a7b50058908d567c780483b39f25b2fb76b226e54fcd06386801ca4df61d8d",
    "monograph/card_to_pair.tex": "7a187eb7077d383a7b92a33223016caa5597c932105530db62aa36e792f4044f",
    "research/frame/card_to_pair.md": "eb2ab7b3739c1bbe464c5192f73490dd46b5392979a222eb8cd3eb82f0f20744",
    "research/frame/check_card_to_pair.py": "55d0386f3586385e1f7f416f9f507bc26f058cce5ff9499ee3c49a3df69e24b0",
    "tests/test_card_to_pair.py": "499fa4360440ef8eb1f18275efa9376e4cf429d13138949e878040e9cf30bb0c",
}

DURATION_EVIDENCE = {
    "research/frame/OddClock.lean": "15a210d27c51a24b4860329646c6f2d38c6f8a614ceba3d9e96e740f31e2291f",
    "research/frame/TwoSides.lean": "6e480f5612f6797a653e326dcd299c8ff2ff744d3112b0ebb20220a12d120209",
    **WRITTEN,
    "research/frame/FirstDay.lean": "626ccff8176627dd01d619d63f19442ae66b1cfd422510d0e0b28babb32afb4c",
    "research/frame/ProxyCard.lean": "75eed3a81ee83c27b40a5738c3159795b49249cdcc04e1ca66cb65d13b33572f",
    "research/frame/Longer.lean": "3c424ed1f6d95ad80dd45a5d70dd823758234d0840338d7791908350256730a6",
    "research/frame/WideGap.lean": "abe69df39d0363e5563b6116a8383e72cf47685b24f193d71f54a0f68ca0b609",
    "research/frame/Summer.lean": "50a74e9934115245a38728c69217efebb4cffb9046f01921ad05bf657d2865bd",
    "monograph/days.tex": "3355d9eb5a8027d535081b8be7ca565106519f6a76ad4611df2eceafb73d9599",
    "research/frame/duration.md": "d916fcb9241366fffcfe8000e234358678c1773f0a86ee2b62fb0a1d9da375d0",
    "research/frame/check_duration.py": "6e31dcba460ec73e750616316f5896c7d719ea33a4f76f51ec4d2d40e72eb418",
    "tests/test_duration.py": "837b2a26f5216a26ce55494f1f7badc8b593c7cc5be292b6849efbc29c774cd4",
}


WIDTH_EVIDENCE = {
    **REFILL_EVIDENCE,
    **MIRROR_EVIDENCE,
    "research/frame/Alarm.lean": "82ebeebc03f6e3f19ecaf717ae64fd0aba80eabecf09aa08b8586f823faa988a",
    "research/frame/FairWidth.lean": "c0dfa4586f859dd8c093c315d0fc43ef14c3d602e53a3c4d3d479a88bb33b400",
    "research/frame/WidthTest.lean": "8454bf90b2365700259fa26efed4ed2496993de140ec2581f29709807b7e9b83",
    "research/frame/WidthClock.lean": "71b7a8b5a7895a5e7ded29fc905ed22f12bfce5156c11bf18aa3f949ad803ba1",
    "research/frame/WidthBell.lean": "ea047d24fd6d42e22f018994826ef0b307a872de3367f2eed041087b17c558dd",
    "research/frame/WidthLaw.lean": "74a3dc263c6297da398cc86cbbcf8fc75edf5f11a10556de2a7c02ee6e927245",
    "research/frame/WidthLimit.lean": "7b77059fc47473f6094f1e67faa2eff2d2cea720aa6f59330c96dbbeace09cd6",
    "monograph/phase_width.tex": "19283ef35ba50deac21650b5651d9392e1dcfa8c38460276f5eccf0408c70b8a",
    "research/frame/width.md": "2f842fbbdc79be798f664041ed901320568fe9932e923f500920e59a42fe4a96",
    "research/frame/check_width.py": "c711835a7c083393d096f47b3feb964b04e46537077d993c62d09e87fc6cf37a",
    "tests/test_phase_width.py": "41d4b2c82c0cc45dc56d8e0edda2f36e3907d406479fa9a70a8015b6718ebcc4",
    "tests/test_alarm_schedule.py": "b9fb82342da0d0f02962490540d69b483d1302a544b4a38fd069f4765f2c28d3",
}


VOTING_EVIDENCE = {
    **WRITTEN,
    **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
    "monograph/second_vote.tex": "a036f25b9a401e1a908354e53e29f15801a9d646b6f9b0696ffa768883371c15",
    "requirements.txt": "76bdac11297eb3d733a009f268e1bedb2a35a2f93de8eb844475384c7cc6b6d2",
    "tests/test_reservoir_ages.py": "0356714377d37f604d94d940119efbb7977241d4f254d64d079d60c7cf791758",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "research/frame/check_reservoir.py": "ed28745e0ad8b088cb0bd158a6222f4ae05715caf569b2558b95237c64981855",
    "research/frame/PortMoment.lean": "632a93f120f20045e58dd3385e69d7d259fcce68770e9b1a5313a36d8850716b",
    "research/frame/PortHistory.lean": "cfc8249330f5362e34f09843c3d9cfb7067b3a3e7fa3a4c821293f0f30b4a941",
    "research/frame/PortPower.lean": "e5598983c6343e11f53911c787f23efeea23b199d8151a654010c14c44994c9f",
    "research/frame/reservoir_walk.py": "79f2da1f0ad3e33198e96166816c329c24fcf313da4dda28d76660346cbc611a",
    "research/frame/two_ages.py": "473949f21445b08cd5e73c7e662ea50df76ed29fffd7ba411cb7dc98b91db381",
    "research/frame/two_ages.md": "6740dbf231635453e6b7b864da3f3f37afd841f6c6f4dc41e948cc3fcec9b55c",
    "research/frame/Ages.lean": "e0ffad0909f1f2c625fe4d5e1d7b5d14a77e3cffc7831bf04f00f1a48299de54",
    "research/frame/AgeRisk.lean": "761d25b852aeec2e7071f7a278181f3954c7bab3a8126efb1e68b3bdbf5053e6",
    "research/frame/AgeRead.lean": "a2320f0b46f35824f7886cbcd469e2a0063cc0a01302d1e5e4897e71d51966ee",
    "research/frame/AgeRate.lean": "0f2e6c083ff268e4cff4a81f2abc4949b5a0fc8c36f9475613e3879fb47cd214",
    "research/frame/AgeWires.lean": "3fd67539c9a1af122904210b5fe7477d34a1a22e8832dc90fbbb593f0004ed35",
    "research/frame/AgeFlips.lean": "1a616e89d6c5e14a54d015b32e450f2f70d735659a9c923736bc7f498fdb6872",
    "research/frame/AgeShift.lean": "821a96ee754a3cf6a2424d3d1f14b3ba49e7a752eb682a12adfb91d27c86b70f",
    "research/frame/AgeVotes.lean": "9de9f3aa6753adf1aad6fcb1f661fd6c91fc1638ddf91bb568da5a405f90d55f",
    "research/frame/AgeSlots.lean": "7f1160a885be727dfe3dd23d501ffc9cd8ea848a5b5bd0ce5c23dd668ecc4717",
    "research/frame/AgeDepth.lean": "942921c71d9d6d6a8ac70136ec2be9e3345b94dca4d210dc6faacac757ca3196",
    "research/frame/AgeSeries.lean": "af676fe2386f293f4f22bf9326188f3917850616e690ed0695140963428a181a",
    "research/frame/AgeRule.lean": "f38a254265ac8e161e290b0fe60fa22d3206aedbe20cb4243a7141b1d378ccce",
    "research/frame/AgeTable.lean": "06b0021947a7656b920d2b61383a9aadddc1e5d661908c72c1d3212a5eaf501b",
    "research/frame/AgeGap.lean": "95fcdb9d08045efabf57dd7dddd8787102c62432c7945e0098b4b227fc5b1b86",
    "research/frame/OneRow.lean": "9c9810bc52f981e46e3ea59cbd2cf48c9e723cccac1f75d4037465414ae809d5",
    "research/frame/TwoBudgets.lean": "47b6553e0634a1dfcd3d009623ff3e6f3d16d367399628738a65e281dfd4ef02",
    "research/frame/BlockRate.lean": "f657b0262a0cbaa32d66f5bb1174b6c5dd2f4876339db479107a5e32b39e3654",
    "research/frame/BackwardsRead.lean": "4deb7c3910a37a95cfa6fb377e88aaa1c4d41b26a2f1ad0be366b737a2a31e91",
    "research/frame/SuffixRate.lean": "823b981e12909357454acb87356901ddcdbc805b8617ae3ebba97d76a8a4217d",
    "research/frame/ReservoirLimit.lean": "fdc45730bc004da30d5c012cea5288e1c90dfbdb868d3bc523ca67407c19ca8f",
    "research/frame/SignedReserve.lean": "729b83a849ba5ba88db036e2e0042aa07daeea4b70b5b05aa9c4920bf0feb1b7",
    "research/frame/AgeCoins.lean": "46c6a50f27fcb6581d663c1f32dbc92b024bb5eb223f0604914f8022d2a7e7f0",
    "research/frame/AgeKernel.lean": "f4a6b4aea384ccbe079964168abe6c79849170d19877382689a359f51c2f01be",
    "research/frame/OldWires.lean": "f6dc1e7fe439464d9c21417d74be62be86b0e45dd21d1dc7a7de993f05e47057",
    "research/frame/OldRate.lean": "393f711ddab9ff782ca2a2d6c631acbe185d1baf86075db803af552c1ad86f54",
    "research/frame/OldWidth.lean": "17ec05cd42605b653543ea881e0f4d3b57bb2022f12489d90563c901800c442d",
    "research/frame/AgeCompare.lean": "a8950660f87adc87ac1476df76ffaa578cf2c1a9e063a19a4980134a9dca7dde",
    "research/frame/AgeNoise.lean": "494319d5089a621f9940055764015d71f170dd0277e9bceb354555adcceb0ae2",
    "research/frame/AgeChannel.lean": "b82258010e9df58463111dd8f2cc2d18350aec487cf486a67aa87ec2b39851ee",
    "research/frame/AgeEcho.lean": "3580ae5dc7f3d7edb85389f1d5714fbce7b2ddb6460510122b988c9dc27d03c5",
    "research/frame/AgeHistory.lean": "8c78fde235ae60e0fb0300c0e8cac6130f9e4f90554681b2ba508ffae9403b51",
    "research/frame/AgeOff.lean": "ad6773a39889f406f64ccd419d2887f8580d6b8640e23f0edf52971f49194484",
    "research/frame/AgeDecay.lean": "f88612539b92905135d189af7be009db772cf873b3c5e7a61ce1bf7f61bebb96",
    "research/frame/AgeState.lean": "7807d09e097e86650637ee19f46ae9c8e9843f31c0c8a55ef5450c81a869bb4a",
    "research/frame/AgeStart.lean": "bb513f317f2e798c17d3def903de1ff035bbe890bcb8fb26c5b85adfab92ac13",
    "research/frame/AgeTest.lean": "e373382c0da7b40b83320c266507a164b4fff7a8904cc2e0aa35c940d7c1a183",
    "research/frame/AgeEnd.lean": "9cf076dc6ed7f586ad0bb6c6c48e1083fcd43c9390d62bb86d2c5b180603d237",
    "research/frame/AgeLayout.lean": "2258b2e31271b7228515f4ffb6f0f75f49bf1c8bafbb6153c65d7498908518d9",
    "research/frame/AgeStream.lean": "fef9cf5f372f44ea878105f0b4c5faafc32b159f28104848d6c1968cb058c692",
    "research/frame/AgeRing.lean": "05eda5d94848d30bd02d5d68cc2c72aacbd4480037b69473e04962af5ec93756",
    "research/frame/AgeBallot.lean": "4992690ecd34e819b6545801117dfc8c8b72aa58b19821146a5c64fb61c8fb18",
    "research/frame/AgeMemory.lean": "ec2688da3a4eac56de83b99788ed6681a1b67195e603024a225b07d3ffbaf8d4",
    "research/frame/OldBin.lean": "5aa93fbb488e300477d6d66a653bc26f061ead0320e5496dd5886fcba8b1ee35",
    "research/frame/OldMajor.lean": "20465841041c4e9c76b59659bb10c9183e8675350f9f5925477098ddca6ac22c",
    "research/frame/OldMix.lean": "14e293cc965fd5b6d0eb2c075cfd4e49658e1ae0c7a6c221f17db049b2a9abf0",
    "research/frame/OldLast.lean": "2562cd69404ed8004d6bac3cfbe5faf6c840c02ab1f2965a3ad6fac0f3d7ebbf",
    "research/frame/OldEnd.lean": "f5d9acf532a181b2782e35187ef6496c7d6dbe57965963c7bd72a951b7930222",
    "research/frame/AgeMatch.lean": "d0d9f680cfb50190102c6e6f1dc6c06d8793f3de886e435947048d7bed5efa0d",
    "research/frame/ScoreFaces.lean": "60dbe9cf6a4e0c9eaf5a76affa3729a34b9cd717cae82e0feb523148c9492031",
    "research/frame/OldFixed.lean": "75c89922b642dbe575783d92d145c936e69d2603903f7a2fbe04836d7c343ad9",
    "research/frame/AgeCases.lean": "6afc5da427639da86e579a3e13860b60383e1ad3317fc1b5fddcbc7316af2d63",
    "research/frame/ScoreGate.lean": "d1a5e7dba37c49bdce1eaf65134b4cd3738e250742fa45905710ab1dc63ca6b9",
    "research/frame/ScoreRun.lean": "a8bf2966c36c5d095e70083de25702c2a0378dab4eacfdc7bd010284ff7884e6",
    "research/frame/ScoreRead.lean": "c399ff9ec525b667a58d838b2d9f6e9d766895ca3fa9583dcb3fc236ec4c0a43",
}

@dataclass(frozen=True)
class BatchReplay:
    """Share a verified list of IDs only inside one invocation of check."""
    script: str
    key: str

    def __call__(self, root: Path, batch=None) -> str:
        if batch is None:
            batch = {}
        if self.script not in batch:
            result = subprocess.run([sys.executable, self.script], cwd=root, check=True,
                                    text=True, stdout=subprocess.PIPE)
            batch[self.script] = set(result.stdout.splitlines())
        if self.key not in batch[self.script]:
            raise ValueError(f"{self.key}: missing from {self.script} replay")
        return self.key


STOPPING_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_stopping.py": "c5e475fc6b5fa25681b0c4a38d1c02bef65455dae4cc08f503fd1cde31822c61",
    "research/frame/stopping.md": "e21838f3f3cc4c57aaeb5b650f8bb2228224a5577f8bde52e1e1b7f435dd70a4",
    "monograph/checks/ch01_04.py": "dfe22234977f5c5136d410531a83ea7fbe429a7f6be192687378d752e9ce5d7c",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
    "minimal/CompleteHost.v": "b79e93f1c77e2354a5ae40d9b69eb994b275ec123ff7619744db334fd72941fd",
    "minimal/SharpHost.v": "050c884d7466dc3723bb7d8695a700973b96980bcde65f043d53eb2d4540cf22",
    "minimal/HeatOrRoom.v": "c97aa60276873141b7c91d6d189f1bfc435607734943eda90a4f99f0f757f106",
    "minimal/StepLaw.v": "ef2d855b9775ad0b4a20f110208ce8663bb1677945777abeb10526d754362c1d",
    "minimal/HaltingHole.v": "6ea21e8129f3423f68395851aac8571c4cbaa2256cff63482c44dde8f351e948",
    "research/frame/Stopping.v": "9c51b49db78f0af943bb00fab7bedee5a5434cd845369057b19e41f905fe661c",
}

STOPPING_SCOPES = {
    "X:thiele_machine_math_spec:spec:stop-slips": "5dd818836e0224e86c1c10089ab2bbd38bcab27fdf74697a0585137c00143b43",
    "L-1": "1f2f445ba4d3310797b9126c5e99c71a625b045d1864da98e77dcfed18ac06a3",
    "L-2": "7bae19c12646cc48e909ca6ab016f31201099adab93f171bfc3576e31d242632",
    "L-3": "98967b46ac0888bb75a1ce708332a4712338d2ef5986fecfaa7900d0c8452703",
    "L-4": "d6d26e66a4d4500e37d83d93ea9e9ead30238c5ee63311bab2051cda4bafb3ee",
    "L-5": "169d874e7d46a1a95cb479b0a9fa6c6fd5c03a0307e4cf9ead42ff5b6aa60583",
    "L-6": "0ed760abc2f1b8cb5d9fcc16eec1d3e4d6941a4c236e69f238d20b0486771327",
    "L-7": "10255e63aee5d8ca07dfde8e1c82f00002407f8b851ed0f0f7599b18ed2ef0ec",
    "L-8": "c1877bf0e6af24a44ced69cadeb963f1f403f535c30d7b9ca57932a64ac1ccc9",
    "L-9": "6c20de5b9e56e649330c4ce0130ed040b7a849641065fb71ee8db56722a3acaf",
    "L-10": "5edf65246f7866125aed7a601f4cce384c3132c94a2314a99c411575f52b46d7",
    "L-11": "815007c50be26917542e1137534d76118f0406a29a0dcde45c5464971b734e05",
    "L-11b": "d67e5c442dd9f490bd7fad838e1c78989c65e38b07e864493b47536c4addb742",
    "L-12": "a18e8269f433344de4a2d37e20f369906888fc085f37d0cbe3d7761e6b130bc5",
    "X:thiele_machine_math_spec:def:thiele": "96580eb0e0b8014cc721008f631527ac1c70936b01dfca5638e3374efba3ebdb",
    "X:thiele_machine_math_spec:def:toll": "40f4d17408bd369548dd158da117dd9f87b9307b6605a782d49db8bf431f069a",
    "X:thiele_machine_math_spec:spec:fresh": "9f97b3de9a827c34dd3155d9dcfdadc4fc7fd4d09d392aa56887f6a894f92c3f",
    "X:thiele_machine_math_spec:spec:step-law": "89a10e645b963aef6d5ddce10f6ea54f7f2ed8a3f3ead47bc6e00b6e2a6ab465",
    "X:thiele_machine_math_spec:spec:keeping-run": "8d70ad8faddea90866f50d10bc40a235baf09dc9d6bd5ebb8deea26c625d6aca",
    "X:thiele_machine_math_spec:spec:stopped-reading": "b9f2a74061955e72088f050aeebdaa0cfbffd9ecb76a6c8b930c46374804b5c8",
    "X:thiele_machine_math_spec:spec:chairs": "c4b7869a92ee9f1c11c535079f060a65fff25d4e18f3dffa48cac95f70f6e7c8",
    "X:thiele_machine_math_spec:spec:5a5b": "eb9b9b03886d9175185b1cd136f803e3811d848b42f3e90493d324e4736a8ba6",
    "X:thiele_machine_math_spec:spec:run-fresh": "7d1408fd6cd12246e00bdc2b9d9442e9bcbb96bf773e6645ea8efe28158fa5c2",
    "X:thiele_machine_math_spec:spec:hotel": "cd50efb51723e99cfa7df8c4de27c80be376e069134a5bb0e5b9a1538d3684a4",
    "X:thiele_machine_math_spec:spec:zermelo": "0c8986faa5bc776391efc6be0fca3d1f4adf51f608c31435d4e80aa58e7490aa",
    "X:thiele_machine_math_spec:spec:all-perm": "97e934c23e1014b5968fda8257100cf7af6057e62a6c2aefb0416ab70ba38f94",
    "X:thiele_machine_math_spec:spec:cut-strip": "d58fd838edb7abc373ea40fbb8dc809190f5af42d55879ef5a58705862657314",
    "X:thiele_machine_math_spec:spec:hold-off": "73f4374abc62c229b6dc4bc15286b968b58986f55219bffa4393842c5da59c3b",
    "X:thiele_machine_math_spec:spec:toll-follows": "610cf8fb100b1002d816b51cb2cceef502610da6dd34514571ff64c422a1da11",
}

THERMAL_EVIDENCE = {
    "research/frame/heat_examples.py": "d470f2c916e7c7349237a4ae07948e4d3e906c10635c47b3f4ace57487b0bb6d",
    "research/frame/HeatTransfer.v": "c68955b696aded12d9ebe244451f337336a8199e72cf0355397c55dcfdbefe21",
    "monograph/heat_limit.tex": "228fdf4421ea4bca658c4c7db17b591b66b165497a8324b30550bf6172e78280",
    "monograph/heat_coordinates.tex": "fc290f5e6b3bb6b0e66e9f0e848805b6f0753be93d032fae6196bd2e2451b2e5",
    "monograph/leaky_answer.tex": "d400dca0c15a637f1c173c55fd65bbdf2f5be7481b804d869f4d8420054c8f7d",
    "research/frame/NoisyVisits.v": "48ac56940a778ce7937407bb6a7e6ad5de897517b4f53fa7f407e760632251eb",
    "research/frame/QuantumVisits.v": "f69bbc4a8352c0ef4c448a1e566250ba9ab98793eddafc5180fb701c178c6d8d",
    "research/frame/WholeStep.v": "f83418d1b22811dd37c2704d5d1cd94905f94f3b03dfa1e454a6814a0ae20c97",
    "research/frame/whole_step.md": "df1a4597d785343df94463f111348a0659a3bc379c74db494b2f5c6032d4009b",
    "monograph/checks/ch00_free_alone.v": "7e47d69577d08ca8903b6464aaee35c6afeb5643094f7d467ed68324d0ede2e1",
    "monograph/checks/ch00_free_alone.py": "b30f765db42e2df0cb845c7889669e0c490b875c3e6b40708d1ec858119e1830",
    "research/frame/SmallPiles.v": "141ecf0502935cc4f286453ce97ef3cc482035e807754e971b9dbaf54add775d",
    **WRITTEN,
    "research/frame/check_thermal.py": "1790517c8b29ce1fc2cfe0992fb63f396e7c94ee762364088fb5e883b548b674",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/PermanentRecordPricing.v": "24103ae8cddf4e87efc4709735be14273afb370edb6657cb1ed0711817c67386",
    "coq/kernel/nfi/PermanentCertificationEntropy.v": "c0151d9f52b82f949aeb53b246c54a1a0f5fd62feb9ce3f28dd6e57ff61b29dd",
    "coq/kernel/nfi/PricingOnePremise.v": "8aafa6f445cdb367ede518bb426d5c00df94f1c2a18b55fdcd1a32f3e9a19249",
    "coq/kernel/nfi/FiniteCertMachine.v": "4f7cb3400766bb921cc94a7f0b59907cfd9095ea377c91f4b90304f7942da55a",
    "coq/kernel/foundation/NecFSqueeze.v": "c8b9729733c7d80662528c1238f6998f1ab4b5fdb2ad5bb96a0a2b3401311f9c",
    "coq/kernel/foundation/NecFEntropyTight.v": "7158bcf3d66fc975cd5da79490b80772879fa87d3a69fdbca46614596c949db6",
    "minimal/StepLaw.v": "ef2d855b9775ad0b4a20f110208ce8663bb1677945777abeb10526d754362c1d",
    "minimal/Recurrence.v": "c5be22ed2e76a5dd6709fa60a5451c824861de40159e70b2bdc344b1a449b2aa",
    "minimal/NoisyChairs.v": "b0c57b5153925d8353f0895ceb4e8dabb94a1f6bc5a56e52792a2c39ce3afa3a",
    "monograph/checks/ch00_free_room.v": "da2279016afea4d41024a2eab7582a10b570c469f0fa45694a9c53436365b0e1",
    "monograph/checks/ch00_free_loopholes.v": "ee22c607938c39605027a23bef1d4160de726e5eda01b1362e987508beff4ac6",
    "monograph/checks/ch21_still_possible.v": "178e624bee9148d5e3458a7950126c0977e23093477ad1486c658bfaf3c948c8",
    "monograph/checks/ch20_heat_floor_proof.v": "ca879b06844e7dd93b2dcb798cc043fd42a965b99fb6a47b00457e851902c965",
    "monograph/checks/ch20_driver_and_exact_reset.v": "e6300966d785a5bbe1aa8ff0b6b62f662ccc9740d0ce208775f5cf9ada851a9c",
    "monograph/checks/ch20_near_reset.v": "5c92890d0d399842726479b2132f01f4e1ac380d8cf8d3c60ff8d1186a5f5ba0",
    "monograph/checks/ch20_uniform_piles.v": "ce258684df30c98fe7e600437be6aeb66d0eaa0bd7a643dca26b8987ddbf136a",
    "monograph/checks/ch20_every_scale.v": "d629c1ef5ef0263f8c60dd3406fb867da118b163517cfc666bdd89ca5b757fc5",
    "monograph/checks/ch20_walker.v": "9b2e8fe3f1f37f22f347f2c648275cc6d78028305401718b1c2b601449fa01c3",
    "monograph/checks/ch20_newton.v": "21d47ecb5cd8b32fb9742df6ee4c3350c61b63cbaeae3a4c81e1216ffcf35edc",
    "research/frame/HeatChecks.v": "cf2225e19cdad6ad3fe3db6c7fcc4e7938308719e8e4c69b35eaaaabb513f6f3",
    "monograph/checks/ch20_heat.py": "c7e2a298d0f044dd9601471668531df110ee49d161a6edd27761f636b804f4f8",
    "monograph/checks/ch20_heat_floor.py": "eb1ef677385cb13fd95c81685b9e6db0a8905d480232b9e43b1eea2483de0c81",
}
THERMAL_SCOPES = {
    "X:thiele_machine_math_spec:spec:raise-heat": "fa0bc0760d320c1852473bec040f6a5346a5dbb3034deca427f39b498c445722",
    "X:thiele_machine_math_spec:spec:thermal-floor": "9a27d3bac220bc32f7df511a62be546bb6245b8d1ae2acfa86eef18fd1266847",
    "L-73d": "81c8069b4e2704b1d74e2580dfdbe738009d17be3769971d15a24382df04d91e",
    "L-73c": "eda6fbbe28e8f170b73bd355359aae433db18e0021688867febc06d6b17d6b2b",
    "L-73b": "3d6e10c64d6585d7f57c57e1739ab56bf49ab08e480b01079e23e262b78d2afd",
    "X:thiele_machine_math_spec:spec:leaky-answer": "66122d1569eb91c3750e9b955a02df5ee1bbe9fcaf18f331e244d6066454f526",
    "X:thiele_machine_math_spec:spec:noisy": "baa9f71238b2784622b46fc1e0dbed6c0407cc07c8e6b20eaba1d51a36d2cd49",
    "X:thiele_machine_math_spec:spec:quantum": "3db7614928958ccc7f340748e59d1e6bab5880cba2fbf8b01653a46770d276c5",
    "X:thiele_machine_math_spec:spec:raise-bits": "b4958a24b5ad22344def5567c4d9e71e0d2287996435fed94340b16be47285a3",
    "X:thiele_machine_math_spec:spec:settlement-counts": "407d466c886221cb47b08337d78dce1326ed5c4637f2b77d3346f8623a4f0b8b",
    "X:thiele_machine_math_spec:spec:log-line": "554530fc9873c89b600512f29db15bd0f79ce0577b8c2602b93f33772b8f6b3c",
    "X:thiele_machine_math_spec:spec:per-state": "d524f9b9f4c0a09d8366ce663e16c3e80131487b585869f05a72f5fd406e05c8",
    "L-107a": "4019362b21328de5862c84bf63e26d2760e172811797eed8b4f38bea48759e5b",
    "L-114d": "5f73445f0cdb0cdf56d2ba03687b3a9f80cc60a63e7bdacdd31234ecc6243a11",
    "L-74": "304251547ef2d0f6a21b880d6f74a04c82812f338f275de5ef6e489d2ff1e430",
    "L-75": "7ddc62637ac1eee7d80fca4e49c1169a42cf1edd7b31ff3a8926974578f44562",
    "L-76": "4121f5419f7fbf18dd7e1a83dcce359637d7e52d71b562755db466acd829a049",
    "L-77": "6c7cdc52cffc04d4ad35bec0258336409ade2b3b0d22bb60ebc2ed961c3be4f4",
    "L-79": "6c17cafa75946fa3e8669317954b4fd76ec54e843e06fe53911c3c90bd775a5d",
    "L-80": "f8eaa9342a6ffbb8598ee24f3e8a4576f17f2619ff7e2ccc67c855f7404f9946",
    "L-81": "3a7af679d7ae5e574a508636e94158f10ebe08da879ff9ce65cbad7b57356eff",
    "L-83": "da8572e06e0700c2893f1706644c0e900dfac687cd58819bc5428b4f0119b23d",
    "L-86": "2a831796f007ec1e80a676136a19cdd8066fa6c7c8d1654fe0c9f9d36bcb1dbb",
    "L-89": "6e571d8ffbd3d1ca9442cbb7fe50edd2a2d9b5d34ac2b8f8b288af47b859bcc7",
    "X:thiele_machine_math_spec:spec:any-spread": "75f673366e135190bf0199b48918787334788cc774146541629ee6619d154c64",
    "X:thiele_machine_math_spec:spec:every-scale": "9f8396548878073c7a2b2a63fc19c99602b22da052db0383eb482e464a507cfa",
    "X:thiele_machine_math_spec:spec:known-state": "870ae767014687f80a6c0c1f90b2224178487c49ae41776b92364e7e0518b41e",
    "X:thiele_machine_math_spec:spec:newcomer": "bca5bdacafd6000749c54059f13a802c424a1c9dffa4afbc3284210e7556420e",
    "X:thiele_machine_math_spec:spec:some-input": "890bef95e1e8b873665e8bda703c597f19d58884f092a5910f6c13aba0a52837",
    "X:thiele_machine_math_spec:spec:three-roads": "1bfda0b9964a60c515d4b04c29070d2994e8931bc4026143cd75dc32a8144b4a",
    "X:thiele_machine_math_spec:spec:walker": "a3108fd705c24c2c255f96ffcdc2951879a3667b4b3a7dbfbda5e07e16210574",
}

METER_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_meter.py": "ed9fad06f0901eb2075827eeb81fc7d858aeb86f1b51a31f5210ca7617cf6107",
    "monograph/repeated_letter_cost.tex": "78e7baa629852d5019f55b84762e185858764a48589cc9838f61298e5ffab66c",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxShadow.v": "78016432ea7b28918d0feb75257c66c718633fe8ce97737d6b5fa0a639c36db3",
    "coq/kernel/foundation/AxProb.v": "21f0a5b84d20dfbb4fb737d3ef1c3ec889838091578fb74bfc889396f0201e33",
    "coq/kernel/foundation/AxInfinite.v": "9dcfa242eb723a08babb2ac5976d694ace519226fe9488ab771b87a54b992f81",
    "monograph/checks/ch02_fixed_guess.v": "d978fcaff55f5856713658862d1c4155de2cb51ad11260c69f4ca351a3141dcb",
    "monograph/checks/ch06_the_certainty_count.v": "6f528a9732e2e744dd7ef93612c044b3679f6df8d447feb340337b12cd827e26",
    "monograph/checks/ch06_merged_or_moved.v": "d35501ce5557bd9a198993b3d6599e5deec1602f3ee17c395dd0fb26bdd1e417",
    "monograph/checks/ch23_wiping.v": "3cf376311965232ab7e069f72161e4dae3e883ae1bffc8c9051b95558bab1fcf",
    "monograph/checks/ch02_settles_once.py": "6efd40a69c1f2a59e5deb0bc4e3414feddc4125f3f1faa956a8e12cf5ec97551",
    "monograph/checks/ch06_looking.py": "c604b4c352447b722e0effe3d08d41ace6518b74037688de5960c03c68205908",
    "monograph/checks/ch23_wiping.py": "760002256b0f9fbbf355bcf63025fcce98c32faa8a92d4ca30c18fd39b8a9348",
}
METER_SCOPES = {
    "L-9b": "e226e6047d85f944bac245c7c6e9b3b340ece07d1e7c6cbf1a9fa7293b35e96c",
    "L-48c": "2b9dca3bd21b0b7feb923f8409c280fe9e408141bab8f7bb0ba809611e3f1d54",
    "L-27": "2955f499e783cc615a6b76ee353317c683801e550be17a616ae23a00d6ea3c0f",
    "X:thiele_machine_math_spec:spec:certainty": "b61f1cc7a0be2f4579312158bbe73dbf1f6045532daca4de705e880059a8faf5",
    "X:thiele_machine_math_spec:spec:looking-scope": "b93e4b5c112c1a58e634a3901ca88b2038d649346e1746d485d4ae0eb1a2a84c",
    "L-116": "dca3ca01fe8df6f66e57f86504ec90acc4e9957fc7a74d048d4b87599ba74729",
}

COUNT_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_counts.py": "80d8156a0518b78934adf59d301f944b831280cbd7deb567fea265b845083689",
    "research/frame/counts.md": "34a8ab958f175069e7168f7ae55ea44ab665a6786a5e864519212b723069db2a",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/CostSemanticsComparison.v": "c65bc000c557b24e4b69f9d4fa60858ef8f5a18da6e62adea72dd492b5daf3bd",
    "coq/kernel/nfi/CostFrameworks.v": "83a703c470e4dc7e28496692dbdda1b37c4eb3bb31986bf05ec8e5b8e3e22203",
    "coq/kernel/nfi/DecisionTreeBound.v": "f90c82d2dbfc53d90a642672d10be76e3e81a871087c8f4c4cb4fc694ce5c4d1",
    "coq/kernel/foundation/NecFFloor.v": "608519cd29ef259a38a41668fcc266102085f4bd6af399f69986cfce48923ff6",
    "coq/kernel/foundation/NecFCounter.v": "88ce66ee33aad246ec17c88e7dc1918cc4bb72d771df2765b1a64823d7706eb1",
    "coq/kernel/foundation/NecFPaperToys.v": "7ac88b61ecddfdd5b00f79acf6f8e8a74aa3ec12c773bb685c48df5aad0854b7",
    "minimal/NecTPartition.v": "8f06dad8fee168ce4ffb572ac5e92cf19289ff78c6b6a5e60bc2572ef229a941",
    "minimal/Grouping.v": "5db89dc033c2fbf23b401cda417d2c9a3f39ef24141883a055e7e59d6ee30fbd",
    "monograph/checks/ch03_price_on_the_move.v": "7388828f2f4812c64e30c199da60930bcd0adab4cca40d7e7a34ef806b5b69c7",
    "monograph/checks/ch10_walking_arrow.v": "e35aa7e3f0382d5d912ed9919944502e4de48b6d154827ec5c410f61ac99bc15",
    "monograph/checks/ch11_one_price_per_button.v": "346cd210c4891ab157a9c351586e674fad5976e0b20e0de0818d5dce12e0a60a",
    "monograph/checks/ch12_count_the_rivals.v": "2237d7bc9c216188c1ce2ef5307e10cd5d52dd99ce6fad679948a6ea00bf28b6",
    "research/frame/CountRuns.v": "dcb34a322983bbcc3f310a93ae280385c6aa555b260a0a674cb05e9641af6472",
    "research/frame/CountQuestions.v": "b1baf0b59be7bc577fb2f34853503a7f92a554fc0b93faf75b49e1fabc00168b",
    "research/frame/CheckedWrites.v": "92b3fe1e330c50b710b2599efbf892105873b64dfd8bd51777895d6a2a4d0e30",
    "research/frame/Descriptions.v": "840f4e53ff7a600d8b11253f37d6e12deaceeca0438ea357b42de23349fc03c2",
    "monograph/checks/ch09_settled.py": "13e7eea66c9a586a1372f601fa50f527f1fc23036c0a7f7c4004cdecd47361fe",
    "monograph/checks/ch10_structure.py": "710a12e8861aca363d64a75665ca58f4a1d87c5964ac18c35c7c71d3f9acd280",
    "monograph/checks/ch11_counter.py": "12e7d689112cd533a336f8d4f6438aee94a7c7f481f185905f21b6966bc3c9a6",
    "monograph/checks/ch12_lean_on.py": "7218840655b38341eb92122f485bc66d62c227137a28c8715d88b5d4f3ef9422",
    "monograph/checks/ch13_insight.py": "be561864b4c704ddfb497e7a3ecdf388f7d1504f70b5f8e3a7c1764de6e7b83f",
}

COUNT_SCOPES = {
    "X:thiele_machine_math_spec:spec:clock": "57e1b154bd256760af3b83fcddcaf0e466bfc31dccc05f0d867f31e038535887",
    "X:thiele_machine_math_spec:remark-after-spec:grouping": "c9f97b5573021612991892b2846f44f7bcacb26577ebd3025f52eb9d48b3366a",
    "X:thiele_machine_math_spec:spec:potential": "dbc39531f18e1a8853b7ba8d0dc4cae1dc78bf3fd060cc9fcbc55051322de4c4",
    "L-33": "33c24e004f5553b8289b782f861f0a8edb5220591a4dfc75cdbc6e946525bac6",
    "L-35": "0c99ea922152a0f7017722b1eb871aaffa7c826b019edfa7d9fb0e87acd532f0",
    "L-36": "3594c358fa3d5ff737d0fe32cba020c8b521a62ac1e9fd4670701ebd47e8cc07",
    "L-39": "8ac7e5d6fefef15f3000d7f88e3509b15495981dead875074b29a313ab217cd3",
    "L-40": "5bd93cc702508919868311eb4ccbbe6931ed0b7a508cfb7bb8225dd3da9fd9d2",
    "L-41": "6ed18b7637b7c3ecd83a12fdf37e831d12ff3314e7b75442d295592f1e503854",
    "L-41b": "0aac2f99894d711f8c2c20c6ba8f1cca7ee998595c0b57f0725d649884846cf5",
    "L-43": "741a563402e503230be1a44873dcd271848299b230abb23b47b809e3956f28a0",
    "L-44": "fa026bcd64214db5fe63693f7a289e9033ddc3a81688904abbaa3633c3653eae",
    "L-46": "58b940984c8f9bb773765b0ef6149ca1d4a894874eee058a5c45f1d3eccfd385",
    "L-47": "1f1e4d94dd657856524fffae9d820dd04cc8513f15fd18d0db6a2dc4332cf583",
    "X:thiele_machine_math_spec:spec:sorter-copier": "1e37cbeb0774bb8aa9fe2401e7f25f7c180cb4e15e1b53dd8015af0d668449e1",
    "X:thiele_machine_math_spec:spec:established-scope": "8ee4977d1d60a7bb18ed5b59d67b1231a42b0429f37cb36313e5578cf5de2865",
    "X:thiele_machine_math_spec:spec:settled-def": "e2eea5662c390128bcc3d32f975b3129d45e904d1ae2ef6b9bc9e45e4eaf48a7",
    "X:thiele_machine_math_spec:spec:settled": "bc8d1c5fb16bb6d4ccdfb1c6f35557cd099c19906c7f6dca37a43deb4b9c7005",
    "X:thiele_machine_math_spec:spec:ballots": "a64bf24afe42dc623ac04b7935e570dc432ba9f7ddd4d5382cdc19e9b4a9095d",
    "X:thiele_machine_math_spec:spec:halmos": "7b2d11a33dfe60ba6730e1e39e11d7e56f59f197e10472b170355ae02711d7d0",
    "X:thiele_machine_math_spec:spec:order-doors": "12600dc12e4323e37d75799a13de09cb439294fc120c5b41a5616939c6720ff1",
    "X:thiele_machine_math_spec:spec:ruler": "3aea8ba1f313afad8172e60b6faab57ff63b5f4d51eef13b439040d60dd5ad57",
    "X:thiele_machine_math_spec:spec:one-question": "b9fa806b69db70961de6120476bb543c8eb7cfdfb04decf08cf91706f8c2978e",
    "X:thiele_machine_math_spec:spec:question-split": "d750e05505bf17be017fa9663774110de40a1dc883f5dc9e6c0b7edb1cb70e0b",
    "X:thiele_machine_math_spec:spec:walking-arrow": "2cd17ff1c99cbc406b475aa1ff74284541a580cba726c5fca96a4e4bf44ffb25",
    "X:thiele_machine_math_spec:spec:mdl": "7dbae407ae07ccf7315860656ca58acf35985675cab740d6e793b309cb919529",
    "X:thiele_machine_math_spec:spec:few-short": "9754adb4796c3a8ac9a82478a4254990f53475b803d7aeb65b0ca95175c75130",
    "X:thiele_machine_math_spec:spec:buckets": "0635fc228613659e93b10ca034515a93e9b2c1679f7ca8d7c4f82928f6f1477f",
    "X:thiele_machine_math_spec:spec:counter-def": "41301fb6da09bb202812f9353b58b22e3bc8ae6764bd927c9df8c0509c406d9b",
    "X:thiele_machine_math_spec:spec:conservation": "03afdb7f7dced2f747942954d5d4f857e9386738ef6cba53516541513d6885ae",
    "X:thiele_machine_math_spec:spec:one-count": "ff884f6ac3313a6b925b206ea165afcaf69e82c1185ee67bfff8d04c6fe39851",
    "X:thiele_machine_math_spec:spec:counter-fresh": "fea7385f8455e4d89cf94bdf961a926ce8f6a0b9b56d97fb5cdddf8965f1de82",
    "X:thiele_machine_math_spec:spec:counter-scope": "cba6512c9347f26c46bfda3722e555fd11f10cad7ec554e8d6de7f1a0019cab0",
    "X:thiele_machine_math_spec:spec:switch-history": "03ca2d5e45e3ee90913a763c6d0c1f19b79da35e6fcc64c5d5c6df9c5b6e6873",
    "X:thiele_machine_math_spec:spec:stack": "e520d8ba0c5183ea0e97e8a82b9dbd64194cbb935405eb81e5ed1ab4a134cd0c",
    "X:thiele_machine_math_spec:spec:floor-ceiling": "54125db9ae5ce4a79a74fb12fa163462528a6361badaca41ced65cee5eae7eb7",
    "X:thiele_machine_math_spec:spec:count-window": "2701287c62d53da27f4073800e7cfbab6a07e7a6a4ca9faa353f3fc3edff022c",
    "X:thiele_machine_math_spec:spec:not-proves-true": "09870ab7ee4b6e3f6b125af2ca4e3fe53f7c27bfebf4d0f3e535df9b5cea82bc",
    "X:thiele_machine_math_spec:spec:narrower-test": "aad118b69017f875fc129c6346900a0318ee9a384d580c43c7fa812c070a144e",
    "X:thiele_machine_math_spec:spec:cards-test": "03ecce655429aeb0e262ce2c8411c4a57957e9bc5f9d23f5a55c3b1e0de2fb3c",
    "X:thiele_machine_math_spec:spec:question-tree": "02681febad0f13e34ead6d134d55c4f9f2141f5a63fb180964ebbfe17005c29e",
    "X:thiele_machine_math_spec:spec:share": "829180d39a1c78ef92e433ce5a7e0bdab10877026ac314f3888a3e0cb23a7287",
    "X:thiele_machine_math_spec:spec:share-needed": "fdc41d938717e9c5b8abbe4955b44e72f563c7568de1000a2029305ab61440f4",
    "X:thiele_machine_math_spec:spec:grouping": "054d6ae5a9830f8990069fc3a67f71cbc9ce3d130e52eedf88efb3a2ffd982ec",
    "X:thiele_machine_math_spec:spec:insight": "31f471fe613548d0c0952f1c73807191f93f4d07a5631ed630572bb1e40bc86a",
    "X:thiele_machine_math_spec:spec:price-flat": "0b73b95224fad7aa709aeaf15354a0e98592b3ccbf9de425d03a0685ff27ad9c",
    "X:thiele_machine_math_spec:spec:no-wait": "49b6ac0d838135b37c423f21dd49031ed7aa900c256aa7c4a23394d81c8653ac",
    "X:thiele_machine_math_spec:remark-after-spec:settled": "3dff581b0086c23ff3f0aa5156d3777fd3dc973afaa8c44ecc1d7cfd9e2f3571",
    "X:thiele_machine_math_spec:remark-after-spec:buckets": "71d7b749b50bf32a38095059148f2cf9e770513ce0ad68164ae298e01ba0049b",
    "X:thiele_machine_math_spec:remark-after-spec:no-wait": "e09c7ff4dc88df8c94a1559abaac5bc264c9d8ac74dc3e8230e7ed5d17ec83b0",
}

COMPOSITION_EVIDENCE = {
    "research/frame/Direction.v": "d8f37a604abdcd437f4691edcd52ec9dc801bb742d88409ab788a1bf5f8702bc",
    **WRITTEN,
    "research/frame/check_composition.py": "6f7f6a66a1e07010a5aaa11b50f63ec430a1f9af9072e4a126c1da63d0074374",
    "monograph/joined_readings.tex": "18ee327c60536b2da831b9755b2422b399d74da431e57d6a29e348f261e82348",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
    "coq/kernel/foundation/ProperSubsumption.v": "3a1c2e6e211aefe25553555b0bea24668ad66f5cd6aad6db16057d9c82432205",
    "coq/kernel/nfi/ShadowLift.v": "0bff364aae4a154beafa7f65cb7d054d768e0951ca7d928b2e9acb7d391b6468",
    "coq/kernel/nfi/ShadowTuring.v": "47a78387c0dea4c4658d8093ef650d85dcf25366b23c1217395b6e8db8266460",
    "coq/kernel/nfi/TuringComplete.v": "cdad37362dd41ac1c4928dbb1470a0e35a1e2e87ad0ef0b72d3329d6e9c19f90",
    "coq/kernel/nfi/PreorderShadow.v": "eca8942217320d67c2c0a55d19f6c73a3807239ca0bd59139829d778c2758662",
    "coq/kernel/nfi/PreorderTuring.v": "979ed1534c262db70c28f5cbc61e4aa0ed29f52fdcacb7019e82624cc987651c",
    "coq/kernel/computability/WLang.v": "c6159d788542b506f5ec8f29b11e4da12123fbce904456c347f5da3c582e5fb1",
    "coq/kernel/computability/WLib.v": "3b515b3d929151f1ab08055093d64b797b3b7672dd89cf4016ee1c707a12a708",
    "coq/kernel/computability/WTuring.v": "7b9b2e9bb6a0c405debfa813d318430e6a796c15b77a9e91b4ee91ddff0a2f1d",
    "coq/kernel/computability/UInterp.v": "21533b8159d5ea4da187d21836ffc7c8f5e2d047df32bee53488e24e9a128ff6",
    "coq/kernel/computability/Universal.v": "5e88781cb9bb79e59ee3ed000bd52128f7210ca4c10bb6ac15704b86841f3e0a",
    "monograph/checks/ch23_shown.v": "8483e4efcaedc91fcc8a82fadc09bed9cfb728a0af2ca0929df88a6e44d2f7ff",
    "monograph/checks/ch23_wired_together.v": "21aa2d93fee410fa6f81dce5ec443e5bc5f024deca78027c4793edd93904a936",
    "monograph/checks/ch23_final_answers.v": "61460d25b1edf905cba14770267f0ec18dba6bc5abf07a18579e33e78f0f3190",
    "monograph/checks/ch23_pair_exact_test.v": "a053c0c281ca8b482fd2e446440a994190ac30579822b3883bf9b99f3810da54",
    "monograph/checks/ch23_what_a_run_computes.v": "f02dc7cee1506a18bcc95308f19ddb36db1a32a829a372000b51f102a7f5de93",
    "monograph/checks/ch16_the_next_level.v": "bd452b2fabb4e382f13a21f9720099c1fd0ae4f1ede179929ffd8bc545121555",
    "minimal/NondetChairs.v": "7aedebc1f94114f28ca9575a1d5cbc3277cacd0052317fb41a6473cb7f786a22",
    "minimal/VerifierSmall.v": "2714d571dd0f745442c498a3e2c2f837e8ffdb7836768f6b4901811e433acee6",
    "research/frame/Closing.v": "f9722a436a46437fc0f9656f7977c311c59fa5f277d495601cbaec4f0d4b54a7",
    "monograph/checks/ch23_shown.py": "3808a9a5440af3dc0fa4d1562c2355c70110acb9446fe54383a64a15dbccb833",
    "monograph/checks/ch23_what_a_run_computes.py": "893216b283f16cdd8a4fc7cdac64f78eab1c7566b93fd4098bcb8392ebdcb788",
    "monograph/checks/ch23_record_beside.py": "323b41104d0e6d84b6f43063346ac0597a0b453df89067f6aa6f5ce24a410ce1",
}

COMPOSITION_SCOPES = {
    "L-109": "3a13bfc93ca22895072c1dddcde22bcbb13d2de2a6049a55848df93c1a89bffc",
    "L-110": "bf0959ae9117e055ce88ea5792d303351af696e3121e98574bc3dec2075c428e",
    "L-110b": "2dd3e10ac27e23eed9186c605d7cf8308aff3be51fbd895fe9c57e981a031d2a",
    "L-110c": "8b9ec220854adcbd8ee4d28a396ebb097ab73a0ff72f180348ec98baeb5f0be3",
    "L-110d": "5f63aa3376d78f30285cefb89f27b0ac177121115c57e05835ce5af66cf1050a",
    "L-110e": "d5545e1472d87cd494d0a2cb33ec5a79c3ba970f8cc2349dc7e52a637c01f229",
    "L-110a": "c8982865f0fffda551a0a26cc1bf7c1c5c6ee262040abf0c31a9bb69e8704527",
    "L-111": "765cbbee399058b2c8ac20cb4562832915d28136eb0d3211cfeb3f60b760e53b",
    "L-111b": "d903bf5831d5adacf60ac9fb5d47f1333b1e8ecb0e934978aa03c1a49c9233cf",
    "L-111c": "f4abce4916ad42c43250bc53aca07371f5bf214e2d34b798d808c8fe15eb2fe6",
    "L-111d": "aa1748e5a619e733f176709f1d9ac74d14baf3960f25308b00178b1f74d150f8",
    "L-111e": "f8cc266337039ff89938537e6819369ddecbac10b2a9328eba274a6c2b117b98",
    "L-111f": "110cf66aca6ca4d622a97316b2543625221311079b2d6f0d7e89c1759f33dd91",
    "L-112": "c15b861e5efe590499593242204a3b1f918404051cb55dac2dd6628cfc6bf98f",
    "L-115": "12e15f7599709ea5b8ae93e56bb686eb4eeb2577ac7e12901c9a00a0591aa094",
    "L-115b": "94853d5cb8dd61966bf95ead6c70ed3d81c3619a9e447b3d60abdc303b4e522d",
    "X:thiele_machine_math_spec:spec:pair": "63da412693e53b5d770df82d480c8cef253040045998ea97df25a214b0f07be3",
    "X:thiele_machine_math_spec:spec:branch-choice": "5b5683e1ce4ae6c159c5bcfdabea97d2fdbe0b01eca17f0d074620743c4f14e8",
    "X:thiele_machine_math_spec:spec:branch-run": "e832c549519bf70e1b5347b41416aafd14df989a87a7d9c50d9b2ee5bfb7f0da",
    "X:thiele_machine_math_spec:spec:turing-marks": "8bb873e0a2e6491da0ac12ce131c6990d986903885de0a30fb59bbde4e6e1019",
    "X:thiele_machine_math_spec:spec:blind-turing": "55a6d1c0639c5a4d44952d91f74ab017c1f12e16fe9e457319e41720a1ccf7ae",
    "X:thiele_machine_math_spec:spec:blind-stop": "0574bd210a30675c9cb7ec796c2c5fe00e0551d3f4c56592caa33d749e1caa42",
    "X:thiele_machine_math_spec:spec:final-answers": "1b969f5d5a856ba6436ae094c3a2a9233fc5f1d9ee31b341a6cfdb067146be8f",
    "X:thiele_machine_math_spec:spec:three-definitions": "43345313f320d77601d77d43d0e142275e1379611abb25527f9f68950e7968e7",
    "X:thiele_machine_math_spec:spec:computes-pressed": "5a10747573a381acb8817fc207e70d69504449430521524138bca6e4bfc15dfb",
}

SCAN_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/scan_budget.py": "d46086416f674a06ebef8ce96ff62bc9031a706db285e9df5534a7f3fc904497",
    "research/frame/scans.md": "e9e0c984f96a764bdbc88d6357ba8f3fb478db243cecf02c24b4f34a2547f50a",
    "tests/test_scan_budget.py": "ffad1f36507c25bab833d85dce99003b5e33f0b73b510d1e830c305520fb4cdd",
    "research/frame/check_scans.py": "7312eb624ca87700122b5ff67515c2e3909c136bcc6d585754a9946dc701e363",
    "monograph/repeated_passes.tex": "3dd29f9118d59e700dbd2f197c92b1f848b773e9f87fee99bd1dd6242525a912",
    "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
    "research/frame/Profile.v": "37dc13a3d6ce794f0deb57b81ee291cddb9c0489849e84e9712f0795b94235b2",
    "monograph/checks/ch22_or_stream.v": "b3809a66dcee7e0f61b536c4ba1d59a8993e1e64e0722f199abe4a742d1ea06f",
    "research/frame/TwoSeats.v": "5807055e9d8541a08d3d6abd58717a57d867e063d1e5a47d25bd54cf4120a7c3",
    "monograph/checks/ch22_or_stream.py": "d8d4d473e1588f741add0cf516e0f64f034ec03c52fc3d75835eaa32a571763f",
}

SCAN_SCOPES = {
    "L-T31": "d41059e8daa82c40d3c92db299d378d8e66b5066832cf7cf2c204167aa53b2e7",
    "L-T31b": "90314e08eb70316d7463a0e5fe5e02c0b271dc6d52b66e56174ab54d17c60a54",
    "SCAN": "5b5dc93959c01cab97b67a190a29d0de7477ca4c6ad47dd0a48c3e6045621673",
    "X:thiele_machine_math_spec:spec:or-stream": "2660c000b5fb9721d1a0a0bf14846b686bd13e6adf20a57c87b53a939ba1ddb5",
    "X:thiele_machine_math_spec:spec:or-stream-reading": "b4e8498672de3ec78a82394f7113354814c3c3380099c83908af53600bf7af0e",
}

STRIP_EVIDENCE = {
    "monograph/checks/ch22_mixexact_search.cpp": "58359713c2ca2d6995288ce6fcfc3431d9b0e80839bf4fec09cbb2dca3e00f52",
    "research/frame/NamedRows.v": "a9a39cafe30d745f7902ab7dd6d037135729ab48e5a1072690e4aa7a337ca439",
    "research/frame/FreeWalk.v": "e8d0fbb49616c0149316cad3e61d1b15043fa25c49e9667fa482a3fcdaf48a68",
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/check_strips.py": "99424a1edd31094e9ace623774e629c13d4fa917e692f30fcaddb29684f18ce8",
    "research/frame/strips.md": "81f3099251f788dfc71c45732a18568befddf6548e892f0818c5e1f96d301dbf",
    "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
    "monograph/mixing_penny_table.tex": "2cc5b3389f8e98741fcb59a8f71697506232a6911c462aa761169b554cd2c988",
    "monograph/mixed_delivery.tex": "3a153949d5f440a0194d70820ed93870be227dabe3859cfba493eba9554d7047",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "monograph/checks/ch22_mixexact.v": "744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151",
    "monograph/checks/ch22_xor.v": "b3616e2595831e84c5ab05252cad61a13ee41894e3f759d232992c8d1b526f17",
    "monograph/checks/ch22_transform.v": "d0e907ddb034bb8b1be5555490ff1f6e1da7a5e42e2a8524ec3393741f87c8fa",
    "monograph/checks/ch22_rounding.v": "22915cee069892e3b21972a3e1c2bc06dc20c37a84317b1d861b2bd7dca48813",
    "monograph/checks/ch22_threshold_clock.v": "e1acb3bd46d7ee0f292b3988edc12a46250a09f2b21376b5f9a9c2514afb9125",
    "monograph/checks/ch22_tree_clock_growth.v": "48bf839b52b80b6c3844dc580f89d56c0e76bd0456039c97aa538c0eda14f610",
    "monograph/checks/ch22_tree_walk.v": "a08d36aad81046af0aca35dbbf0d80ea423d37f6024d1a71bd9c31003ad71926",
    "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
    "research/frame/Gap.v": "2d44cbd209d3dbdce825f1812bd244d53e1e623afa44e13acc01c11773963260",
    "research/frame/Orders.v": "e364159d8c1a0d65cdd1470c6336a451ff3352281325540dc8217ff909fb807c",
    "research/frame/StripChecks.v": "290303a858a35c3fbb853bce791423bf057ee663400d3804272ba82645a21090",
    "research/frame/WordChecks.v": "a829ea0d7e2f1e688e6da05a786706f6e075a95e221a2869c8f7ea08c0a5d154",
    "research/frame/BoardChecks.v": "f106e6c72b492c7c3e7572af1bc7f687edad321d76f6225ad33e26ab1c96e378",
    "research/frame/DeadlineChecks.v": "a2504abc9f8a59a756d8f0ccb5cd1124153e2b44e4300b2581b883b2f87b7702",
    "research/frame/GraphBudget.v": "8a2e633f0ba18ee2e44dc9393c7b82cd757df3cbeeb324369ad3a5a800e2a136",
    "monograph/checks/ch22_toll.py": "f96685ab77e772ddda06990bc44acfe09ba8a845bb06dd55e3a3f1206dd17796",
    "monograph/checks/ch22_mixexact.py": "0e859bd46677c87265ba4c563be837c570ee935096a33a1012b0a56f26220f7d",
    "monograph/checks/ch22_mixmarks.py": "6959769b296bbd61088d59e1187e87a1c072077004e8b5301f6cc6d999da78da",
    "monograph/checks/ch22_xor.py": "92ba3e33ea4c5021de3aa3a548d421ef4800507b80f88e09de119778adf150a9",
    "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
    "monograph/checks/ch22_mixwall.py": "0cf81b2888a72c8d6025e95bbec24830c990f8511d217712495582d06ee94169",
    "monograph/million_links.tex": "a651cbf8393d5703bee9b9819dfe0901068317810d494dc0ec8e02d6d9d6352b",
    "monograph/why_three.tex": "2014a91cbe01dd57b29bcafa54463af2e8767dfa0117edebcf5ffc62acd1a990",
    "monograph/tree_times.tex": "02cb4ea11213bf7601a9559867201642bf19273a9246cffb393e31862cd0a3e6",
    "monograph/tree_threshold_clock.tex": "15911813b7f135cbd301e15c99cac146ac3e3eecd72bbd0079e65e43c262d550",
    "monograph/tree_labels.tex": "5946fe3b7cc2a73a580b3a9dc3728e7bec113bc22c21f181586ec91b8122dc53",
    "research/frame/ClockComparison.v": "26faed3d244559cbb2ea6a3d9d264dfda78dac56f9f283cb072991bec4f67cfb",
    "research/frame/Butterfly.v": "fcb894bf7ad9bfdcf7f37a677733ecdeefb16115b19a37c824a35623759d517f",
    "monograph/checks/certificates/pace_groups.v": "e416cda6f3eccffb652f89f2fd9f6a770b263f4ee33cdb1e0263356dc5a6b2d8",
    "monograph/checks/ch22_mixclock.py": "8e1b9717336e1682e19462efb5607b48dcb2bf8536028903d302c14d2e146515",
    "monograph/figs/ch22-butterfly.tex": "d722db652ac77976876348af4f84742c1f5598f6c8dc48c58493002b33ff8f9b",
    "monograph/plain_clock_bound.tex": "c711cc16201087811beddc81de8810ec2ce1cfe475bda2fce091e525a72a161f",
    "monograph/tree_pace.tex": "2dd38398af641da1854cf84c7df149c5cbde7060b29f3073ea99cb5783f08f37",
    "monograph/five_register_clock.tex": "c51d5d6d03fc3c6bf9cf4a34404006af207ebbbdea7cd96f97f02cc59d4d1e0f",
    "scripts/check_ch22_layers.py": "aee10c91840e2b463b9eb3d0d16ba7a6869ee3486360daa110a68d51d2e8fb66",
    "scripts/layer_table.ml": "2a159decd201e056890eeb296f78b7bf241b35866c6cf563f0902fb89a69f45f",
    "scripts/check_ch22_four_layers.ml": "8b95f3028b5089e378fd85356b05264e3a15756140d3616f5cae83f9be717da4",
    "scripts/check_ch22_tree_layers.ml": "74c8ee0f8603d21524dc2b55e0bfb2a8d3624d4a146fb640611367c8bc03e460",
    "monograph/checks/certificates/plain_four.layers.xz": "b66f0201ddb0175e89126f4e4c0089fade0ec1e74aeb37bccb435cbf83498536",
    "monograph/checks/certificates/tree_five_seven.layers.xz": "bc93bd26dc75fe8840f5240c43f40ff03614b66338a648248be5d2f1e84eb78b",
    "monograph/checks/certificates/tree_five_eight.layers.xz": "4db9f26d295099f544cb3f0179b1b20649f49e48125603563dbf78b66f9fed97",
    "monograph/checks/certificates/tree_five_nine.layers.xz": "97d867572b4c4bf7c42a4c1f9b51bf95eb5d5556ac6b60474590fe212a5c598d",
    "monograph/checks/certificates/pace_four.layers.xz": "46132adc0f93dbd868eda85d8e35d5b5d8c08c09ffbc959f41fc48c9625712cc",
    "monograph/checks/certificates/pace_five.layers.xz": "54c0ca665be191080e5e7fef3cbb4e120fbdd52424aaa3554afb6ad492b3987a",
}

FIVE_EVIDENCE = {
    **STRIP_EVIDENCE,
    "monograph/checks/certificates/plain_five_replay.v": "51632f3494a5119e9b7b25885dbc374dd24141d39d9b2f54722e889c41b83d1c",
    "tests/test_chapter22_closing.py": "c3675e2375eb40619eaa38d5c1e0b3088379107766e419ee6762e8a283512c81",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}

STRIP_PREREQUISITES = {
    "X:thiele_machine_math_spec:spec:mixing-book": (
        "X:thiele_machine_math_spec:spec:mixing-wall", "L-T3"),
    "X:thiele_machine_math_spec:spec:mix-read": ("X:thiele_machine_math_spec:spec:mix-walk",),
    "X:thiele_machine_math_spec:spec:mix-play": (
        "X:thiele_machine_math_spec:spec:mix-read",
        "X:thiele_machine_math_spec:spec:mix-free"),
    "X:thiele_machine_math_spec:spec:mix-normal": (
        "X:thiele_machine_math_spec:spec:mix-play",
        "X:thiele_machine_math_spec:spec:mix-free",
        "X:thiele_machine_math_spec:spec:mix-whole"),
    "X:thiele_machine_math_spec:spec:mixing-exact-scope": (
        "X:thiele_machine_math_spec:spec:mixing-game",
        "X:thiele_machine_math_spec:spec:mixing-wall",
        "X:thiele_machine_math_spec:spec:mixing-ceiling",
        "X:thiele_machine_math_spec:spec:mixing-play",
        "X:thiele_machine_math_spec:spec:mixing-exact",
        "X:thiele_machine_math_spec:spec:mix-read",
        "X:thiele_machine_math_spec:spec:mix-whole",
        "X:thiele_machine_math_spec:spec:mix-free",
        "X:thiele_machine_math_spec:spec:mix-gap",
        "X:thiele_machine_math_spec:spec:mix-back",
        "X:thiele_machine_math_spec:spec:mix-lone",
        "X:thiele_machine_math_spec:spec:wall"),
    "X:thiele_machine_math_spec:spec:sorting-floor": ("X:thiele_machine_math_spec:spec:question-tree",),
    "X:thiele_machine_math_spec:spec:wide-reading": (
        "X:thiele_machine_math_spec:spec:wide", "X:thiele_machine_math_spec:spec:row-shrinks",
        "L-T12", "L-T17"),
    "X:room_time_erasure:thm:floors": ("L-T34",),
}
STRIP_SCOPES = {
    "X:thiele_machine_math_spec:spec:mixing-exact-scope": "e4e747a9112ff59969cd3c44cf18cda741f1e192a4f233d83d8d1870a9baed2d",
    "X:thiele_machine_math_spec:spec:mixing-book": "94cef38eb1368374d52225236411b7c81e22674fc3d6febaab87f58718e3bc5b",
    "X:thiele_machine_math_spec:spec:mix-play": "b4e4d688c4d2beac90b8d5d070a7cc752f050b06f02d5a4ec7a87b6085c59269",
    "X:thiele_machine_math_spec:spec:mix-normal": "04fc8ef37aee26165b5df6827575c0390383ada1c04f943c2b0036d92166194e",
    "X:thiele_machine_math_spec:spec:mix-walk": "91e886a8e84c8b79fd1656f0f370befee35bb633a3ac3f80021649860ff6228d",
    "X:thiele_machine_math_spec:spec:mix-read": "6c0845355eaa84a4a0d23fe9f2177ea5a6fcc11f499a23a7ac97f89f315888ad",
    "X:thiele_machine_math_spec:spec:sorting-floor": "f58cab7c140a6f207a73a1de0602901e0b2c8fca2b1e421904407ecc59e98b40",
    "L-T7": "13ae3d4b4053a7d7d8981daa6c4088542a1ef4d161d6d9f409a24df3d2ee7a7b",
    "L-T17": "8dd4db318229a95b64807133b2c60d51edaf4a00a2cebefd36e4e484f9af2b94",
    "L-T22": "e4e99e3352efb005bae13c1d50dbfcdb850661c250ccecedcfb2d59c038154d4",
    "L-T27": "22d4d0dda4378aa498d5292c1fdd7818af877a241f273f32fa1414e9d5ff46d8",
    "L-T30": "5508b6ca7c9109ee9a08a955264dc2b2e5dafda0ff24d92a6ed2601879cd5701",
    "X:thiele_machine_math_spec:spec:mix-anchored": "86b6582ff65821d5f48349795f4cf513bbf1e32f133163bb2335b3fbc7e76f8f",
    "X:thiele_machine_math_spec:spec:mixing-game": "f99850b42205ade8d8afd7154b1ac385d7a6be14354b92310202522be1c8d01f",
    "X:thiele_machine_math_spec:spec:tree-pace": "27b0c93a77ec351e109d2383dc761800aac7e2190d02169b498ba233f5e1ae66",
    "X:thiele_machine_math_spec:spec:wide": "c0cac4409e6a2aac907509d7c719554f1476b40e8fca098b6244ee77df1b926a",
    "L-T2": "ce6aa3c18d7956a5da420cd6b45b332f64faeda7197a0d92cb7d639da191ad19",
    "L-T3": "731e046c078752c111bac79d7ee14140d88052e88b84225a7bf74ea00bc38e8f",
    "L-T4": "8d1a1e6ad3325fcbe92ca135ae8d312ddd28b19e288caf58d84bd10d06a15515",
    "L-T5": "1d8667ad056cfe9c518f8cd1d5ff181ab36b1075dea3ae999dd9f5b0333aa6bf",
    "L-T13": "83ac3f5ccc70a5d51bdfebaca23bfb160001808aed63701e8fa236aa24c82fd1",
    "L-T28": "cd4103e11bc3631e0b6a030c27e3d84eca3ae3d6a73565d73217aaaa8985b4ed",
    "L-T29": "cac703031d9848d03b392a3f5ef16431c3e6fa13bdff55d9e2d61d38cd4e013b",
    "L-T32": "89b3160bd35991260a9ce6e779e7387054c1fed54bd031cf7fd7ecb77320871f",
    "L-T33": "194bbf1173e5c220c20d46db71d0ab1381659754d5444b951cdf44826641dc35",
    "L-T6": "6cdb536a6c5cee82c7d246421efb934c1686a5fcf871accfb606ac3c44523592",
    "L-T8": "3c8ff8fbf04294cede6fd6f2a320e499a40449fdfa734fb52275f163a6567df6",
    "L-T9": "7eb9cc2a7aecdb59d959b51c152800376bc51d6efb8d404f181a442d0d72f767",
    "L-T10": "7825353f8da106fced4ba6250a87e501f8970d5e912345ebb6cc592c3db88930",
    "L-T12": "387df96c2aba9f6c2d0eacedcc046e82a323469edd2402c9b52fd93365436ea1",
    "L-T16": "7692c9e26f9d8bc178cc8aeb67aa54cbdc714a6ce8640b36f9d0625443ab163a",
    "L-T23": "01981babc788a0716e8fbc32137a017155f9f9fb89dbdfde2766508e7ca1b78e",
    "L-T15": "4a0f68da0a0adfa3f3f68ed443bac1be271ec689a5f7fcca83def4768dae0e61",
    "L-T19": "58e461fba64dfc6ed219f7859cfe580c1fd75375717f0663ad47cf659392305f",
    "L-T20": "ebf60dfb20d8405d083cb73885d87229d101fd36fcabd28553c36854b8bf3be1",
    "L-T25": "5e960f6589a88259b602ed52c0bef15d12409d5076e13ba021ea6d510f51f570",
    "L-T25b": "74d91d55be98786780748761a0f3144e679f30b5993284745001dcaf531e81f1",
    "L-T34": "cbbb6d62588150065a0f216bcfb89c34b75190da46461c1b359c869ab626c741",
    "X:thiele_machine_math_spec:spec:fold": "451dfac522e5aecd88e75a86dea98babc88aeee41c53dd99bc2a9e06d6db2f80",
    "X:thiele_machine_math_spec:spec:anygraph": "dc3c284ea131b84102f92319cc9905bc77878303d4905405ad288b88b7d4e173",
    "X:thiele_machine_math_spec:spec:pin-basic": "fc97b46caf9916581cae3891ca1f167140de4391945a159dee46716dd08c98ee",
    "X:thiele_machine_math_spec:spec:pin-grow": "217a076fc2feda9d2ecd93e14281475f31b6693218edd8ded636e1880329f910",
    "X:thiele_machine_math_spec:spec:pin-free": "6db9d641d277bbef4bd44c9a0c2f5fd53614fdf35cf01af1022b1ed6887d1c22",
    "X:thiele_machine_math_spec:spec:pin-merge": "fbefa3430052854a966a811df924abe8a85e4d87de27bdda7052af7dd696cf8e",
    "X:thiele_machine_math_spec:spec:cut": "9f6047c78a64df2b6a13145d8d241d9c3b825771edc34c3562c4a9ed68fb0c49",
    "X:thiele_machine_math_spec:spec:lone": "ae92ba8993ad4f69c88cf2a3af079a3f47b0e4bc76c354a8b224261f93ef6505",
    "X:thiele_machine_math_spec:spec:mix-whole": "5f83d15a90664b6c18e11abdbc328ad588ba99fc5a7029d65af11feb6624d49b",
    "X:thiele_machine_math_spec:spec:mix-free": "fb0b55b4bc89c6dc3cedb1e2de1229a55765a5dc09f2a155ae62402c0b0dabb4",
    "X:thiele_machine_math_spec:spec:mix-gap": "52febd62ae6a687ca99bcaa4ca4b2a1aef6e9c06aae53aaffc02121d16bffefb",
    "X:thiele_machine_math_spec:spec:mix-back": "b048e2513af43649df100746a9382cf4cae014637205e0ff8c45d20160b5214a",
    "X:thiele_machine_math_spec:spec:mix-lone": "bbf8971b634fc48c1ac1ad7e26d9fd7442cba6be81c797f88e57e280bc7690e3",
    "X:thiele_machine_math_spec:spec:wall": "bb1683097163fb18b18eba95a6035c29a6e2c96258aa8d40b0e3ba26059441bb",
    "X:thiele_machine_math_spec:spec:pin-normal": "1be055d0941e184f360f3a852e6ddcfd5720abfe77c71116d7b79e5bf1ad3ce5",
    "X:thiele_machine_math_spec:spec:wall-number": "578e4f5d8191524739d0d6b3063c076a891721ead6bd00d41e102846177d1a62",
    "X:thiele_machine_math_spec:spec:mixing": "52b15d6b51d4b7a1c7e34625b3639b808b6d31217cd7e856e233ea222c397285",
    "X:thiele_machine_math_spec:spec:mixing-play": "2f6278ba75bfba9306e7487814dd702a943a58a1e2cff3ab2953060457b12ea3",
    "X:thiele_machine_math_spec:spec:mixing-wall": "ada2d3512ffb591eb13b153068976fd998763ce78e4d1fd99486c8d2ab14b834",
    "X:thiele_machine_math_spec:spec:mixing-ceiling": "7d0f2044d229f5978a6412a4d24da9196c773c7c8209be542b638d2c22a5666e",
    "X:thiele_machine_math_spec:spec:mixing-exact": "70552bd9e585e7ee0720d2a6b205ba4038a8b4ea726eb39dd8c092485522859f",
    "X:thiele_machine_math_spec:spec:pace": "f88b8fe084e3b755ce16053625358c302c97346b968a1bfd3cf36ddf5c8664ed",
    "X:thiele_machine_math_spec:spec:pacewall": "4019dc809f4a3a203d3be3e047575ee7c47e793211c671f629cdb443f44e2299",
    "X:thiele_machine_math_spec:spec:timelaw": "0f51a6f7399ea9e237f32741a279a88bdf7ce3c87e0f4e15aedac154b0be16e3",
    "X:thiele_machine_math_spec:spec:projection": "8d81322e96dd41c63ef44596f9fd9916952993605c09d09f80e874f3d43941b2",
    "X:thiele_machine_math_spec:spec:rounding": "4185d314aa784c08d46166f14b088b4a8904e1a03870208a15b13dbad1680843",
    "X:thiele_machine_math_spec:spec:prices": "3c44642c0ef05cc540f5cae963af4e2bdf88c76b043864a6ce836107958f6fdd",
    "X:room_time_erasure:spec:cut": "4f7b72c6ab2a8c39ea1fcf8c927b0f99ffce0aafa06a2e9dc237491979cfe1a8",
    "X:room_time_erasure:spec:lone": "6fe996c3393d2b99d6fc1b35862d7773f50f444d0f57ed4547ccdba527d81d55",
    "X:room_time_erasure:spec:timelaw": "1749a6c20bf96a9df9fc0bd3b6a47c144dddf4b92727020a1fda4837ccedffc0",
    "X:room_time_erasure:spec:prices": "0e77d100a2b6c4d7ecbb62d7258c5e4760f4fe5c7f243b41bcd25c352b8b7d44",
    "X:room_time_erasure:thm:floors": "1891d4f1a2cdec6215fd4023833c41c1c5084b32668231a2eba4977817c86ca9",
    "X:thiele_machine_math_spec:spec:wide-reading": "746d5031170d56679ab5ecba87081f54537eb63c22a211b205bab297b66f841d",
}

PEEL_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_peeling.py": "589971ea954333590e157e2e594e9be73f123b5dfa3439f723aaa0d2c641a266",
    "research/frame/peeling.md": "1bd9612ae4e29f4d7c34cb42ce8e2ee84004f79e587f7af3ba7d74185a4983cf",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/CostSemanticsComparison.v": "c65bc000c557b24e4b69f9d4fa60858ef8f5a18da6e62adea72dd492b5daf3bd",
    "coq/kernel/nfi/PermanentRecordPricing.v": "24103ae8cddf4e87efc4709735be14273afb370edb6657cb1ed0711817c67386",
    "coq/kernel/nfi/FiniteCertMachine.v": "4f7cb3400766bb921cc94a7f0b59907cfd9095ea377c91f4b90304f7942da55a",
    "coq/kernel/foundation/NecFRepeat.v": "23f8b4f10b3c90954197feae5ae2ea60b5fd7526fd54c0c47d1614f645c48b44",
    "coq/kernel/foundation/NecFFloor.v": "608519cd29ef259a38a41668fcc266102085f4bd6af399f69986cfce48923ff6",
    "coq/kernel/foundation/NecFCounter.v": "88ce66ee33aad246ec17c88e7dc1918cc4bb72d771df2765b1a64823d7706eb1",
    "coq/kernel/frontier/ObservationPolicy.v": "9e38b3d63a1b3391977ee45a2af8eafaa75e9b9f32d8eece5210260f941e7cb3",
    "minimal/KeptDistinction.v": "758bb1d14c02e76350fad194fe7718e5869bab42b2ae85e6ad575712d654d82f",
    "research/frame/HistoryChecks.v": "b95ea17c04eee6d88751ff1e2efffb2a361d9017acbab1ac4a4846c3895a65be",
    "monograph/checks/ch00_the_point.v": "7a55cf185da03d9a2c31a33f79ee52b340258ae1fd15f12bd1c0ec6e8245d317",
    "monograph/checks/ch00_free_trilemma.v": "efe86ec589b2650f34b2a831862f5ab2e19046c65a297e4ab7cba2b837143ba9",
    "monograph/checks/ch00_free_room.v": "da2279016afea4d41024a2eab7582a10b570c469f0fa45694a9c53436365b0e1",
    "monograph/checks/ch16_the_next_level.v": "bd452b2fabb4e382f13a21f9720099c1fd0ae4f1ede179929ffd8bc545121555",
    "monograph/checks/ch21_receipts.v": "c379aaa7f2edb9b812852927989897c4047e6f19ed3d5b998f2884b2cbe7905d",
    "monograph/checks/ch00_free_trilemma.py": "51f1e86ff3ecb3143737b00bd738ec50e7c2d2513f3b27340e9114845dd2e0de",
    "monograph/checks/ch00_free_room.py": "0d2be5f5be9c05326eebdc2a8d070c938a9ec125e1c3e9a213ab1120e49499ca",
    "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
}

PEEL_SCOPES = {
    "X:thiele_machine_math_spec:spec:counter-not-heat": "a2790d6e8afb15b0392a5235d4224f3a0251b686cc3a21b12e47712e1b428953",
    "L-87": "1cdc87817351a75bbdeb533a97331edcc6a9e9061e7a0b67bef4543d8b4a95c0",
    "L-94": "ff9d69453d372ae96967af5d7c60636617d22840ec5c4ba0349d2830791802f8",
    "L-94a": "3aefed77dc1695b0db7fc849e7d0d7b2a0218f63687aa421912ad7785fed94ac",
    "L-94b": "29fe09aeed5cedef9434baae72db8f62a42a1b0fcff3a68bab6c14fb86a32eb2",
    "L-94c": "ad4016cc614e874662806a878c7d1bebf90c638d9455b87446ec82c247acfbf1",
    "L-94d": "8f13184c7dbe82045603fec27828d6efc1e9e17d2ab61d3522ef9bf616ca8464",
    "L-94e": "a795ec79f106cc438b83af8977847118590e7eb94f980eb5c8ed8b566b1f2f64",
    "L-94f": "d1cb839b14e6c93381c3d21a927e42aed8e4be2547084ff9cf4bb58e4bfbdd6b",
    "L-95": "5f18b57a3383057d7555c7299e7ae399057e6c9400ed0e44bb8d4ee16571f48c",
    "L-99": "d21491c8b5e48e36ec49ebc52a99ff7a3421a1694efdb99319d17bb97844e0c3",
    "L-100": "be9b8901b8f9f4016a205f92d1fa383ce62cf72001812694ae266db856487faa",
    "L-101": "c348b31d1529d2300b6d190fc7eeb655bdb997ef9ba0ff0c31ede78a96da9c44",
    "L-102": "f7d9cfc52a5f70724718967c7c8174470193c0fe1a2d94610f1453d64b35ee4f",
    "L-104": "e07b2c10349b53901c1e3418e4426ebc038e8b5f2499dd4869e66a234458d24d",
    "L-105": "5f55df424d4d4259a597f28b3263d73d35b0c3b7990605827590a2cb653beff7",
    "X:thiele_machine_math_spec:spec:write-once": "921d03066ff9b71fa1552fe6be6bfe3c6ee9564ca1d78bcd75e1751d79dd9e6a",
    "X:thiele_machine_math_spec:spec:write-partial": "ecdfbff9a79c4e275fd6b6e2edf4e585912cf7044cb74857233f818afd88f704",
    "X:thiele_machine_math_spec:spec:history": "34dea701cae5f4cfb7bb813dd73e18a2a423f41563880d202fb8f1374f9c6ac7",
    "X:thiele_machine_math_spec:spec:peeling": "b37b835d15d65e840a030cc12f6f59014feff952bc3667d1600697dc2579b167",
    "X:thiele_machine_math_spec:spec:cup-prefixes": "492d0ff80e11e8f4cc7729ac989a1cca3612814200861b5f6c7dc08c8ed05d19",
    "X:thiele_machine_math_spec:spec:calibrated": "5ff4d6bfa280f1788ff22b6edc9514c0e7a1704cb70257731d387362eb8ce073",
    "X:thiele_machine_math_spec:spec:receipts": "91e6aff044dce853c5677771a7ca49bcaa85503b5f32b628b2c8b25acd95f5fa",
    "X:thiele_machine_math_spec:spec:parked": "908848dfdc513011b236707cc1ff6a239f8f07bc9b8ace17a35cadbbab56e3bb",
    "X:thiele_machine_math_spec:spec:finite-counter": "e78bcd9c18176f13a99fea6102c8c041afebac915f14758b955b46a924bcc46f",
    "X:thiele_machine_math_spec:spec:eight-state": "4beaa3f39790c6d1a4f898464d36d61f3ae63042dceb12306b8f956352db2fb0",
    "X:thiele_machine_math_spec:spec:repeat": "8b77b91e41430c17f6c1ef584dc2fe5ef6e29cf3fa510a61842b5fbee8106f47",
    "X:thiele_machine_math_spec:spec:mixed": "66fd2daaa5a84c0c0a996ed125210b68deed8c02f0cde48d1ecbc41d1e2889cb",
}

CUP_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_cups.py": "48ee36c0f429b69d6e5381cd686e94c4fd60066c5f6451c1255f201496b22c31",
    "research/frame/cups.md": "e727af9a78c9fa657c5cd27612f6251b68c0dc85cdba01eaac48168f4d5b9175",
    "coq/kernel/foundation/StructuralCore.v": "50da2eb9a97df43dfa14cbf2f54030ce2c916db2890e5d4d3142d9c9445028fb",
    "coq/kernel/foundation/StructuralCoreCover.v": "2dbd75af1dace5e1241d47043b217a88ef2198e505696efac3db511201b40012",
    "coq/kernel/foundation/StructuralCoreAnyBase.v": "ff8be5bcb32d4c6575827c120870e1a1f9ef1f808de68cd0d0df2635cc7648d5",
    "coq/kernel/foundation/StructuralRecordAxis.v": "ec839499c1be35148c388f4e1a947e22addfa1b41ee83b06c68e249e8e95cdc4",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/foundation/RecordAxisDiscrimination.v": "215332134832fe2bb432b6913f75cbe6bac9ea829e4cda9146bbd84ca09fa8e6",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
    "coq/kernel/foundation/Surcharge.v": "822769a1ba2824c4a60a69fc5fd0647ef26bdd392e68a06e8f692b6f1d1a2abd",
    "coq/kernel/foundation/ProbabilisticRecordCore.v": "be31992c53179a2fed6dab076818704a11728e0c4cc0126aec8ec3dddcfe90f9",
    "coq/kernel/foundation/ProbabilisticRecord.v": "7cd608c514344e9200977f50fbe867f40ce84922107818f3818d939ca6b66378",
    "research/frame/MoveCups.v": "509ae524c1cf92923be39ddc491e78662332f975fcca723fac83af87a4f173ab",
    "monograph/checks/ch14_box.py": "6be2c4d6e9d9fc4738a3639fdc64d7943f62046aecd0813bd7bafff2557c38b0",
}

CUP_SCOPES = {
    "L-48": "8bc052c1fb893db98ae5c7ecc792a1ff19740807b7d5bb4f4d04c372ba626d2f",
    "L-49": "95f13b93412af8e654ad796bfc2af0702659bc367409af26ea922d597d0ea68b",
    "X:thiele_machine_math_spec:spec:box-is-cup": "a9f655d89af4b382bcd1cf1ac2a72105be70dfce6ace0b2ab61d555e6a093855",
    "X:thiele_machine_math_spec:spec:clean-start": "ee60a84998a8fcb71e528bcf3f271710672b943cb7a5e86858bd88b8e7ac14be",
    "X:thiele_machine_math_spec:spec:toggle-timestamp": "85ed517184f29275451fe32021e38ab66f0c324f41b98dfdb7b6f589ed7442d3",
    "X:thiele_machine_math_spec:spec:history-cup": "ac3d47c7c90c3934ad72979a3ac3286e42ed1f3cb6a30b70be9d393165a1cdec",
    "X:thiele_machine_math_spec:spec:free-choices": "576048ad1c87d5aa7f24f3eca8e0c0e293b51e30c440d573604f3b0179438be6",
    "X:thiele_machine_math_spec:spec:random-box": "1257d5cb3644c7b4eafcc293aaf4e013a5582b658ea6cf899ff075fbfa0acbad",
    "X:thiele_machine_math_spec:a-cup-and-a-die": "f54a3fa18c3ad73e9b9fed725b3d25bdf08b4121f09aca241531205ab4535a5f",
}

GATE_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/check_gates.py": "6b7856489f991f4ef6bc417e4e807005a0bebf5b13284f6745692c0c4a69b04d",
    "research/frame/gates.md": "8bc35a8c57d4f7bac36e33db25fa2d765cbb79762684e8a37d4daee878d813a0",
    "monograph/checks/ch11_free_moves_leave_it.v": "89d973109072d28360ab88f4bd1d467ce37b42f73d2cbba07b5ed9fbd86d8caa",
    "monograph/checks/ch14_reset_wire.v": "f04e4a81fca27707a97eb5b5f1ccafcd7259ebdb781980a080ee7a8f1ba2bcf5",
    "monograph/checks/ch14_one_change.v": "167ab7111feb85ef3b86cf8fdee72fc18bd508f7d7e54f86e20d1a90dc33f703",
    "monograph/checks/ch14_a_cup_says_yes.v": "95203c0936b3d37d7299a4a402577fb1fd33842c203f252a9b61dccc2bf9ac8e",
    "monograph/checks/ch16_the_next_level.v": "bd452b2fabb4e382f13a21f9720099c1fd0ae4f1ede179929ffd8bc545121555",
    "monograph/checks/ch17_cannot_rest_on_itself.v": "e9ced06a900949565a33c3cfcf50e9d33831f86e3db381051bd846f2d243e0b3",
    "research/frame/Gates.v": "54f2fe182a2967b9c5c3dc36be7a26758b7542de4527b99ce87c4b15433c1fa7",
}

GATE_SCOPES = {
    "L-42b": "a5cb0d4196427035018c7f5bd9245a47d2cc03bf7d278e98606fc8334aeed177",
    "L-48b": "edbbaa1beb473b07130391b884e39266ae03dd3e102886b26cb725caf74a9932",
    "L-50a": "da83d3e8632e12a57e55b4ad0c6b5e2bf43c7462931e2c1238fcdee3e8dc4c1d",
    "L-50b": "1969f0c1ae07cae361dc849b132c2786950537f82ec03122919cd792f4b77ac3",
    "L-58a": "c54eb68ca05e756ea07af81cfbc7190ec25caa799500fcdbaa54b0ef1ba23924",
    "L-58b": "654b5a155a07341397c47fd43d5b2d9eb86329ab1631862caeba85743df6858e",
    "L-58c": "0c40cb29affac11a125b61e28d9e482d09646fa1cba6aa97e65dcad70d1ba4e1",
    "L-58d": "b4fbd3714e3bc023e0c434876e194097b34def4c0b9817d5143a58a55aaf9e22",
    "L-58e": "f0b5b68278848a85dcf0ed28f8d0e96557e15038b384ac6490ad72fc5dbdc50e",
    "L-58f": "ce59583c1f605ed4ac86b1e22ee9ebd7f5154ace507c0497614be61457f16e38",
    "L-58g": "fd7edf161c40af35f68350a4869c42da9c6a9db11f9cfa2a5fc88488e9c1ae1f",
    "L-58h": "058568718d05f76dd58945494a8700dbec25f19b15db089d11ddec33b7fbb688",
    "L-62": "0ac56e62773ed8d7343798a3ae8e73e70d4419d9acba499553662d3f9a3e33f1",
    "L-63a": "1a1148c15220b8a9604efd8948e4f322d560cedb8a973a15cf409cfe65ffb46c",
    "X:thiele_machine_math_spec:spec:return-arrows": "498f306c80ebd2fac370e84b6c5f72260ed0f816347a9841b67ca02d40476215",
    "X:thiele_machine_math_spec:spec:reset-wire": "c01ab2feb173b873719c841f83f78415d5b88c4c257140091c8be0ec7e8f996b",
    "X:thiele_machine_math_spec:spec:one-change": "b95a8bd783f9de2f303242ad46eb77307f5e2891cde46a2cc45cfe928ee64686",
    "X:thiele_machine_math_spec:remark-after-spec:one-change": "36adb1a08aa79ae224d58d31a4a34aaa44b36eebefe32723d040c41788fa7109",
    "X:thiele_machine_math_spec:spec:standing": "c8d6036fecbc3bf6429098fec3b35768cdb8e58c1b1801f6b398e43ffe3cbd20",
    "X:thiele_machine_math_spec:spec:frozen-read": "b7a1a989e6ed8a197309a6c4cfa68d8076e816d68389efa953d583faf17b24e2",
    "X:thiele_machine_math_spec:spec:grounded": "031438547980808369af4e694d2e88b1c773b5c9654fb096456da0ce089f1ba7",
    "X:thiele_machine_math_spec:spec:scrap": "515b8084ed78d990d730ec9a3255241a6e0268c72ab9ffe31983707c15d1c25f",
}

DESK_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_desk.py": "851fa2cdee26ad45837bcfbfa42f37d9b857c031168e89655915858be55d6896",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/PermanentRecordPricing.v": "24103ae8cddf4e87efc4709735be14273afb370edb6657cb1ed0711817c67386",
    "coq/kernel/foundation/NecFThreeState.v": "c2a8cee9893b297a7601a71b8b98905b1c7264a98cac21e6ee48f512a646d9fd",
    "coq/kernel/frontier/ObservationPolicy.v": "9e38b3d63a1b3391977ee45a2af8eafaa75e9b9f32d8eece5210260f941e7cb3",
    "coq/kernel/reductions/TPMQuoteGap.v": "2de0defccdfe405b4f1975749f4bc1abd89a1cbac2b4dbb1cc38bc3406b8c722",
    "monograph/checks/ch18_claims_about_the_world.v": "512d3e8bf03bf2b874aec0e4503015d5dd3e4faaa71718ca0491f3df06a56915",
    "research/frame/Desk.v": "7e03ace8e76aafec6744bd3afb8ea08aa5f05999ee41da7e744fc7929cd1600b",
    "monograph/checks/ch18_five_systems.py": "82b2578163fd27a71070258355c08ea2179c287ce60249d14a90f18b98241b83",
}

DESK_SCOPES = {
    "L-66": "2eb184c1a2e9296515cad35ba765cae31f93a5f2af32cc3e079d2d8919051c2a",
    "L-67": "1cb8f098a9cac817ce5d9135cfe47cca487014678852e05380e09ac60024d158",
    "X:thiele_machine_math_spec:spec:yes-side": "20c6a20dda47e0ff7d384cbd8693f9bd0ff46844320d2b53ff2bce5051138911",
    "X:thiele_machine_math_spec:spec:quote": "fb8268b0b14b9353e58939058c09207211ea8c4bc2f0f4a908f98c1ed7d4fd51",
    "X:thiele_machine_math_spec:spec:schedule": "ae97c28f56950ab9ca9f6fa03a942826821e7acf4477ed4f2e0cdb4e7aa89082",
    "X:thiele_machine_math_spec:spec:merkle": "b7e6f2c91b1e0e17fec347963733c7458e92fbf4c1d6200bfa5436b925003830",
}

PRICE_EVIDENCE = {
    "coq/kernel/foundation/NecFThreeState.v": "c2a8cee9893b297a7601a71b8b98905b1c7264a98cac21e6ee48f512a646d9fd",
    "coq/kernel/frontier/PointerObservable.v": "5c8dac5585ee6d03cdac69f9ca271549b39e58972b79653ab40baa849c99eaee",
    "monograph/checks/ch19_worth_keeping.py": "4b2dce6546142b8bb8230791815f588d080f5cac96514a62f7eabee0d9a64dbf",
    "research/frame/Passing.v": "4ae34cef355f25a7aae7de89e217698b1a5a8630696b5e58ebfc2ca574625939",
    "research/frame/SixPrices.v": "bedcb2c44d6abea38a2a148fbc433a4798357de105a207fa4ee77bd8d575adbe",
    **WRITTEN,
    "research/frame/check_prices.py": "cae99520b84b826c47d1c7129bab2082e7e0e6677ed698ee90093497ef3f756c",
    "research/frame/prices.md": "96f16a9c23c784caf00b41e51581bfb2c1fad69c2c348576d23c9f5ff0736e37",
    "monograph/checks/ch01_04.py": "dfe22234977f5c5136d410531a83ea7fbe429a7f6be192687378d752e9ce5d7c",
    "monograph/checks/ch05_more_settled.py": "74a6c78b9e7a01a6ae92d98ed15c79347b444f3f03f9da6d8e4178ce2357092b",
    "monograph/checks/ch06_looking.py": "c604b4c352447b722e0effe3d08d41ace6518b74037688de5960c03c68205908",
    "monograph/checks/ch07_window.py": "4a3edbc6b27af10ff8fbddc8c435b2f452f1c1414a2f949d8b117fb7e47b1dca",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/PermanentRecordPricing.v": "24103ae8cddf4e87efc4709735be14273afb370edb6657cb1ed0711817c67386",
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
    "coq/kernel/foundation/StructuralCore.v": "50da2eb9a97df43dfa14cbf2f54030ce2c916db2890e5d4d3142d9c9445028fb",
    "coq/kernel/foundation/StructuralCoreCover.v": "2dbd75af1dace5e1241d47043b217a88ef2198e505696efac3db511201b40012",
    "coq/kernel/foundation/StructuralCoreAnyBase.v": "ff8be5bcb32d4c6575827c120870e1a1f9ef1f808de68cd0d0df2635cc7648d5",
    "coq/kernel/foundation/StructuralRecordAxis.v": "ec839499c1be35148c388f4e1a947e22addfa1b41ee83b06c68e249e8e95cdc4",
    "coq/kernel/foundation/GrowingRecordCore.v": "6c798bb76875f50df0563e73181f327e74de91afec674755efccb5de998dd140",
    "coq/kernel/foundation/GrowingRecord.v": "6d247225e183ca9168d57877996b36891bf585bfb59aeb9d828ea880a7a133b4",
    "coq/kernel/foundation/AxLatch.v": "cec87eb3bbc06d56f3c13abf2101ab6b59cfd6855dff6ba7514c978c1c06f081",
    "coq/kernel/foundation/AxLatch2.v": "5f3c83e8fac2f7bb1f3e450567b317e53c0f4debc8bd0ccd99d02ac607a69917",
    "minimal/HeatOrRoom.v": "c97aa60276873141b7c91d6d189f1bfc435607734943eda90a4f99f0f757f106",
    "minimal/StepLaw.v": "ef2d855b9775ad0b4a20f110208ce8663bb1677945777abeb10526d754362c1d",
    "research/frame/Stopping.v": "9c51b49db78f0af943bb00fab7bedee5a5434cd845369057b19e41f905fe661c",
    "monograph/checks/ch01_whole_state_and_rule.v": "a9348ca56eeff31a3dc8d330ec438926d3590aa3d7228f37f49643d916e64a15",
    "monograph/checks/ch03_same_list.v": "457c9d155268804218c5c38a0a9aed4c34e364586d4bae6fe5f74cd86f0e036e",
    "monograph/checks/ch05_without_the_third_rule.v": "9e4a84f9f1b769ebe6e47df1c26e72c893d1f43e1760dc3fbde31a86a1ef8c47",
    "monograph/checks/ch05_how_many_cups.v": "6c7527fce8cc0ce480fe4f92f6086864f31d321273473afa0932ca97a6214465",
    "monograph/checks/ch09_lines_and_dimension.v": "1778ae07e2618bf2a595746cf3f96dcd709ac6d8858b9fd886885a7f7025afa3",
    "research/frame/Prices.v": "62a7b9b24ee3541673a90a844cced391af560ab0988628df527b6e4503cd35ef",
    "coq/kernel/nfi/ShadowPricing.v": "aa36c352a756303c1a4cb56b4f28c03356c54be864b308f767a87785455dc949",
    "coq/kernel/foundation/AxWindow.v": "7858829437cf7599b04ef5c453ea4aca788b14fef6da0e627568c839e5f2d7b9",
    "minimal/CompleteHost.v": "b79e93f1c77e2354a5ae40d9b69eb994b275ec123ff7619744db334fd72941fd",
    "minimal/SynchronizedCapacity.v": "1bff0e446dbbeae7e86f786d3cce8c1ee1986e030c1ac2946a02f86cb4adecbf",
    "research/frame/Landing.v": "7c33975965c91a403f8b9cf64d0cd224d63190df56f480c2da71f89cb1de5952",
    "monograph/checks/ch06_a_second_look.v": "8bc8854d2f2b4cc4d5782d57965433f09a47b709e75ff6b06ba0b4ca08b48819",
    "monograph/checks/ch06_merged_or_moved.v": "d35501ce5557bd9a198993b3d6599e5deec1602f3ee17c395dd0fb26bdd1e417",
    "monograph/checks/ch07_every_check_so_far.v": "d7ab20173e9376866fbaf1953f00a690c019f3f71d4c57cb8a521165be316e98",
}

PRICE_SCOPES = {
    "X:thiele_machine_math_spec:remark-after-spec:show-move": "a38294a55d09b687d18a0ef1dca2fcdb548111f0e63473ae1dcad6038b8071be",
    "X:thiele_machine_math_spec:spec:show-move": "2c2f52d489d06e35e000c081741c13a091d9650cd797efdd9b3c569fd0196492",
    "X:thiele_machine_math_spec:spec:clash-row": "c5be43a0177e0edcea0c614480a54939b6d17ddede4e2961164def9b4d4958a2",
    "L-70": "a9b884154a03b3516b4261d6e1d0d9f03eebd27cab7d03cbe9d0cdef1e9e9df8",
    "L-72": "1638a69614ad79fd8c6e04d334376e69845ef0ba3e5ed108cec802e9972c6cda",
    "X:thiele_machine_math_spec:spec:carriers": "74a248d37789d8fec92db38d2213081f766a2d81d1fd7e1ad101bf1cda5b61a3",
    "X:thiele_machine_math_spec:spec:ceiling-chooses": "2a2ef633a744af2a5151a406d694c260bac30c67ab635861d15d20baab48e216",
    "X:thiele_machine_math_spec:spec:list-no-choice": "1783817079c22e1af0ddc35ffa2a8781469dfb59bc257426a4a126f5fb82dc05",
    "X:thiele_machine_math_spec:spec:pointer-def": "c20089c96421e4f9b220362e61ba9d6cbd9e5d98b07a90a1e524127f5d2cb24f",
    "X:thiele_machine_math_spec:spec:pointer-unique": "d629bad48e838e5d80d9639f3b882c21ca0da5dffb47e0422ee72ac33d1bab07",
    "X:thiele_machine_math_spec:spec:three-states": "dc5a546352e12dd852d34e6eaec9858155fa57993e08c3f0a3554f30280446b2",
    "L-3c": "a9d39d63b0fc75a4f3ee176a238e0aba518d545a71d58c8f9938cc87df77792e",
    "L-13": "2837df64ae655a29a0690662dbadcbc341110c18f04cf95bca516bbb747e97d6",
    "L-14": "058b0937536c6425eece55c5a665c5864dc9ad36d3df84c2fd8b55daf8c42b94",
    "L-14b": "778034a050bc9c4e27232c8dce0d60bb6ed45f002262303bb7a1bec1b9898a4d",
    "L-15": "a6e2914c31e07ba541b4af1abbd5faf175e1bd09d5e39ad3ededd8235d64d554",
    "L-16": "3829936982a94693118a3e9eca39bcef64018dfb790cac826bfae98bbe1e0974",
    "L-19": "2f127bd09d2d96a2014ada8b783c31429c71479d9692c7f2e085fb5c7e6d3fe4",
    "L-20": "50f39acdee0c255cc872d5661e1aedf8b3810b9ac5bc133d995b8335549f164c",
    "L-20b": "46a43b94ce9e36cdc3ece0583c94818f9aafc8e08cfaff2275d1af03c0f74db1",
    "L-20c": "850988f5da14782d702e1c105c1d11f2d25f2a6eb966f54dbb503ad9f419f6f5",
    "L-21": "27542abebdbdf3cf021782443f554705c143ffb29ee9615c77e4573f299fbadf",
    "L-23": "3dd5b9b6d4ddc4c418c979fb1e8808c56ee8727ade770ddb86aa9cb3d7d392e5",
    "L-23b": "854a3f67b63035ec1e3b01209bae42139028b8ddcc802ad575d86f9e3d862f4d",
    "L-24": "eb28f4ff9499b1cc02b24ad4039afe511e8c3c309731e7ad442f1219615cb1de",
    "L-24b": "6e288f0f144e97a37dd0ccb0894638277641eb010dd566ece2d88b49f1099fb8",
    "L-24c": "ec7885d94793df14744291892aa2d6b163814d3294582ac49c979fea6b67b541",
    "L-25": "b78135489b4c22acb708ab5f1d1338d98d38f7607596f23419f84187035e9521",
    "L-26": "e0a0300bb7e0bfa81031b1c4d42008308eb866c39e118b859132fd3cb56d24aa",
    "L-26b": "697f4ba424a5ecb4c72e077a6b51b25fd83ff66f5b6760f2fccf74ab9ced92e6",
    "L-26c": "fa2487e3a79af3633f1fb2749c8fdeed366ed7ce79283fc7589616b572a14922",
    "L-27a": "c503a525ce6a87a24f22c259ce7785f380d727a33e6b261ad382faa7bfecbeed",
    "L-27b": "761b36d68c58da7aa24f1a2264e4e9ec303e18eb47a0fae05280d91f4b62fdfc",
    "L-28": "0673fab8f3d789968ae01ffcd31cec6dc435b5a31186afa41c3d1c28ab9ed645",
    "L-28a": "138a66f76d806bca924a60a9cd723c4b7e4565016e569da8adc106d08cc1e37d",
    "L-28b": "5b139ce9c7154a266af7226cd240814cc8a35e4ebc5a736d760e2270344117fa",
    "L-30": "8aa46e7a2e71d1dbf27871e1a12d9575f54a138ec492c843eebae8ac408c10a6",
    "L-33b": "e26d1757e939a2ba5835268affca396c5cc8ac9397bd9afb6fea2c91d6c4088f",
    "L-51": "8650a3322ecc29793a976303014e3cf24524d8b9c139368e4dbf4392df0db9bc",
    "L-51b": "8a4d04cea935a742b82978afed00c2e3717b5f40d6e2071873abd161403595bf",
    "L-52": "50f60114ddaaa31497843bc107348347ed51a0ee6959e1533583971659bb58b3",
    "L-52b": "003e1b7b97a77d61f66eda6b2f4a459aec02e42860e8481d40938c0d3a6f2401",
    "X:thiele_machine_math_spec:spec:demon": "83cc20aaeea75eeee206200755d7661f7fd756b9adf8c254f33a1144568b4c14",
    "X:thiele_machine_math_spec:spec:row-shrinks": "69d342f100dcbe4f369479d8cf6b64a1bd25bb92515152e7aea2f6884aafe249",
    "X:thiele_machine_math_spec:spec:watcher-not-bound": "756c5c68aa1d8a35c2c19c5120fab81893438f9d72942456a4c6e51fd7db7dfd",
    "X:thiele_machine_math_spec:spec:ring": "cddd79a73bdc095b1f68154a6da186519f7d0c5ab9a04e5657e8d04b8d80dfc5",
    "X:thiele_machine_math_spec:spec:finish-together": "0bde6e1fb46c65bd108a92e886aa7857daf48c95fff91de94b9cd2d347e586ec",
    "X:thiele_machine_math_spec:spec:reader": "40e8aa1f6de86019313e73352b4eccbbf1a47250f0034cd96088246233f7d45b",
    "X:thiele_machine_math_spec:spec:four-readers": "8e1cf15cdebc8b2f25a3869bcef7774bf96d0eee63905223e9df845d75ebfb4e",
    "X:thiele_machine_math_spec:spec:album": "ca3565fbdde22e0b50ed444489d2d1dc157d35fffa5f93b9a8d78c79fe915f0d",
    "X:thiele_machine_math_spec:spec:transcript": "e0a520bd124a7bda25c64f6372d52918a6477a1ad3f8a6dec03bf01302e5b674",
    "X:thiele_machine_math_spec:spec:and-bit": "7145179dec5fed1f51b139cd9aa7aca6539392a6e512149221c124789194bf68",
    "X:thiele_machine_math_spec:spec:clerk-def": "dc4f69af3be81e572c2f68dabc9e983f420406e2fe4586484f96e03b312e2ef0",
    "X:thiele_machine_math_spec:spec:clerk": "11f2b60cfa625934418fca209f7e5a7261d206118cc017bf6032f2f917e2e00b",
    "X:thiele_machine_math_spec:spec:two-computers": "a0446c124df6ee41d064e22264053b0cb7f45f0a9b65c4b09ee42113ede281d2",
    "X:thiele_machine_math_spec:spec:finite-chairs": "c512405a98e6b3e4b368acd3ad62f6f0f0d1e785ff4bdc0d7d357d5c78a5416e",
    "X:thiele_machine_math_spec:spec:crush-pile": "44a5efde9610f5f1f1e95faa9422d88ee33e1d32f54db9b5314f2859edff8a39",
    "X:thiele_machine_math_spec:spec:halving-piles": "8ede18e961d0005f08854e6501c9bcbccd73cceef9ba70a59fc52576cd98c9e0",
    "X:thiele_machine_math_spec:spec:bennett": "f72e1dfe45c193796d666f1fb40a09fab32989a46c9604480e5d73369b1e208f",
    "X:thiele_machine_math_spec:spec:merge-or-revoke": "aa0c86aba9b74da3f2a5a4ea07e076f11a2f4a6dd1ae694a6d62c79c9cd65964",
    "X:thiele_machine_math_spec:spec:three-cards": "fed9dfa358a1033b4b7c3dfdea67223644ac12c36b28bff3ee87f874bf1fcb15",
    "X:thiele_machine_math_spec:spec:forced": "69e108f1dc523d1dc963cfc7d302cea801e534082209f8c938e63fc67a3a2864",
    "X:thiele_machine_math_spec:spec:forced-kept": "1a7eceed3d9703f3f08bb3836aa47ef71c5f25e972cf59eb4597654713edf6de",
    "X:thiele_machine_math_spec:spec:three-doors": "14db2c1cc0d722eb90530a6bef9442fb49085bc2d7352983c6bcd5ca21b12bb1",
    "X:thiele_machine_math_spec:spec:halving": "94e1e78d83d81efbd900dffe408b020ed91d454e183b9b01abc4915efe9ae41b",
    "X:thiele_machine_math_spec:spec:worst-pile": "b6ef9a31b28462defdc778c4e74a691471eec822fbd9f2a31e047815c344a0da",
    "X:thiele_machine_math_spec:spec:squeeze": "4d6c34b53e3bcbb19e0b339b22bd9a814595a0dbcd5731d5bad8868fdc44794e",
    "X:thiele_machine_math_spec:spec:run-count": "696bb692de98db806e284b30ffd3f8d8ebf3a2c05ac98fab0e307b5b41d3ab9e",
    "X:thiele_machine_math_spec:spec:latch": "dd74726a397435cc45bf8b457aa87fae011d02ee13be467298b8d4074bff7b4e",
    "X:thiele_machine_math_spec:spec:smallest": "1ad258f3c46990c72931d2fd3ca36a91e2aaaa535f2786a92ba166ab198058f7",
    "X:thiele_machine_math_spec:spec:coin-lift": "f841da417e7d4294c0d79ba9b9d148051b1cd7ed752e5630a9718a90d800fc2c",
    "X:thiele_machine_math_spec:spec:which-question": "925bebd847385ae9cb74a7332a64ec652428db039dab2af2246616dcfb8b2606",
    "X:thiele_machine_math_spec:spec:cheapest": "80c04f22190d050788fa387b3441e62284c1df811499fee4a7d3accf525d6d41",
    "X:thiele_machine_math_spec:spec:cup-latch": "435fc4c0dd512cdad82bb8e0c6ad8b90b2a915b9c29cd04eddb7f9932d56c0ff",
    "X:thiele_machine_math_spec:spec:row-cups": "5db32f268d68e6d63b99fe54cb1597df7cdcf8e01be86c2ca79f395d36745458",
    "X:thiele_machine_math_spec:spec:antisym": "e2e016ed6da28241f7ad77f1a9a8d5a1cab0ab3f6dcff595c02be65b6463a1cb",
    "X:thiele_machine_math_spec:spec:turns-up": "6199fc02b0efbbad8398a0208214854f876f76b40c5e66c30b09d0c99e980d65",
    "X:thiele_machine_math_spec:spec:toll-cups": "38a136ee93f9ef369bd6861d34c5ae9162e33b3e0186ace7b24e946734a84a0d",
    "X:thiele_machine_math_spec:spec:one-cup": "5339fd9c55146292a1f212422893648b1b041f7760d71886f6827ee0b19da1ed",
    "X:thiele_machine_math_spec:spec:how-many-cups": "0c5ae0310014592240ac7a81839552018bb475ffd592b558745b03c7be75a29c",
    "X:thiele_machine_math_spec:spec:toll-direction": "410460ef867dc97e74bc016e9c8538d1eeee5b5517f1d2c62a4021a76ff5f0db",
    "X:thiele_machine_math_spec:remark-after-spec:transcript": "957e08eaa8492d9b0097b464f4afc77d88a208c5f72353c8d1e1075ce8e9d85b",
    "X:thiele_machine_math_spec:remark-after-spec:coin-lift": "35e8c718c943b2588649127bcee04149a1749f391599b5b7f3e164f9dec5fa61",
    "X:thiele_machine_math_spec:remark-after-spec:cheapest": "a13639dccf5967aadf02742c114d59cdc806eb1f0245f71165a579791041df0d",
    "X:thiele_machine_math_spec:remark-after-spec:toll-direction": "d590f425f097af58612fc073c8a9ca8aef2ec56ec0db3ae45d03f363c5751bbd",
}

POINT_EVIDENCE = {
    **WRITTEN,
    "research/frame/PointCheck.v": "4a3d790b8723b97968466dc9301979b300fbff85982cbf931f94db476a75db0b",
    "research/frame/check_point.py": "7fbb3c58c39397b33920273d83ea7332722f3ff4745cc8de9e4830c827134946",
    "research/frame/point_checks.md": "884c76d0f15ca1914272a575e0dce0d3a9be8706876696d7b001e8a8c827ffa5",
    "tests/test_point_replay.py": "a1d31864e8f1479c97c3981aa7d9f55e0ecbef51d658864111d4c6c137afda22",
    "monograph/checks/ch00_the_point.v": "7a55cf185da03d9a2c31a33f79ee52b340258ae1fd15f12bd1c0ec6e8245d317",
    "monograph/checks/ch00_free_alone.v": "7e47d69577d08ca8903b6464aaee35c6afeb5643094f7d467ed68324d0ede2e1",
    "monograph/checks/ch00_free_loopholes.v": "ee22c607938c39605027a23bef1d4160de726e5eda01b1362e987508beff4ac6",
    "monograph/checks/ch00_free_trilemma.v": "efe86ec589b2650f34b2a831862f5ab2e19046c65a297e4ab7cba2b837143ba9",
    "monograph/checks/ch00_free_breaker_runs.v": "909b4bd49ee004d15997dddb15bf0c46c6a9e51bbf5dbd100294ec0046ecdde3",
    "monograph/checks/ch00_the_point.py": "791b355b152d495071f8a96c419c1739bfb5966c2017f8755f04b70dc81ebe64",
    "monograph/checks/ch00_free_alone.py": "b30f765db42e2df0cb845c7889669e0c490b875c3e6b40708d1ec858119e1830",
    "monograph/checks/ch00_free_loopholes.py": "37d178895162eb847cabf3a2b9f9acc6737058569e9123ba76dd4416100c84dc",
    "monograph/checks/ch00_free_trilemma.py": "51f1e86ff3ecb3143737b00bd738ec50e7c2d2513f3b27340e9114845dd2e0de",
}

POINT_SCOPES = {
    "L-P1": "7f4034939f5af3e89b13ccab752ee4816afb585caa1f39e9b2619d0d4b13f36f",
    "L-P2": "c462f2af8efe89f34d5fd1497cbe33940bd05b7531f40c6007070ea017302deb",
    "L-P3": "478d2992920a08a524eac729214bac06747b6d54bd5dc5ca6700220ae0ff3a69",
    "L-P4": "5c21af1e30093551be2cd43b51a403f60a56c6a47bb87c9fcfe9eac876effc33",
    "L-P5": "c81000c57fda5739e289ca44692c7b11055296ca9a82ba2f35edc229fb22f9e9",
    "L-P6": "e082b50f0944f8d05a30200abe750fa01a604f804bc9233cadb300229e502d26",
    "L-P7": "68c98fe782953e775c779ea5c6803bb3b777f90567fb2977168c93150209a7fa",
    "L-P8": "7d0b7b9f2cbae1d88489cdac6832857979f27644d70f700c77940808d447440e",
    "L-P9": "2b2b9629fd609067f98ae9f5b1f2d9ba7c7a0a92f0ac3b53579b7f6121ca1875",
    "L-P10": "f96d3ef3389c0d5b8e68713e0b4c8dc1d353026a4f59eead3139b4646908a2e9",
    "L-P11": "b461b2166d39a3c60471154e22e52c29e085f985481542a41a7e320088db71e1",
    "L-P12": "41a179e89eb612311be2a5016bc297ac45870fad1b316186415f60c622c04433",
    "L-P13": "2c46fed757f4c05ced93b50e39e68a6bbfcf5e9c888d8a781e5539922c5bb67b",
    "L-P14": "c8e05cdb28c1158c24b78e0166ef6677bafa9f280ae9ccbbd78d53060e7ddbeb",
    "L-P15": "0b42a28a48775144e97ec8da3186eaaa825cf0b59095daf68a4b1130d53cd6f9",
    "L-P16": "db880736cdbacd58f5ba75b416d5bf53790d95dd2885ae7ccc7cb63a8c806c92",
    "X:thiele_machine_math_spec:spec:pt-place": "ad475fc45f9a1d4f9f2c07fde16c5d475babfabe9e81a198dac9182b5d3b4360",
    "X:thiele_machine_math_spec:spec:pt-three": "7f2bf8247292040a1408e858fc935351f15e01bffe0ac739be83690e481715e8",
    "X:thiele_machine_math_spec:spec:pt-machine": "5eeae69c0df983afc42addc868b4dc424d2d4431573f221c7265f86b3fb74a84",
    "X:thiele_machine_math_spec:spec:pt-merge": "6e9c4aca14aa7520edcc4cf2ad99b9b7d1abc69b5965ea5aa1ce3312c1e33871",
    "X:thiele_machine_math_spec:spec:pt-whole": "9df7864108b9552e4424b91814da42172801de47fe55775a0ec315bb2d6491ea",
    "X:thiele_machine_math_spec:spec:pt-two-worlds": "2a27506786eac7fa95f7d73d535b9658a23ee449abaada2235d3c6f6eb61cabc",
    "X:thiele_machine_math_spec:spec:pt-end": "ff6e1a9f98afa32d49951fc14894a820b5c83195a4353d133c02c3cbbcda508d",
    "X:thiele_machine_math_spec:spec:pt-end-merge": "6869bfd3c5f55b21870486f2d903cdd60e0f5c01d043ddca87138c01942c7421",
    "X:thiele_machine_math_spec:spec:pt-finite": "5d5cb6cce1ffd09b4df9cd65810242ab4796153bc56be22fd6d0a9b136df1c28",
}

KEEPING_EVIDENCE = {
    **POINT_EVIDENCE,
    "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
    "coq/kernel/foundation/AxMerge.v": "79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56",
    "coq/kernel/foundation/AxThiele.v": "53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab",
    "coq/kernel/nfi/CommitmentVsErasure.v": "f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390",
    "coq/kernel/nfi/PermanentCertification.v": "0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "minimal/NoisyChairs.v": "b0c57b5153925d8353f0895ceb4e8dabb94a1f6bc5a56e52792a2c39ce3afa3a",
    "monograph/checks/ch00_free_room.py": "0d2be5f5be9c05326eebdc2a8d070c938a9ec125e1c3e9a213ab1120e49499ca",
    "monograph/checks/ch00_free_room.v": "da2279016afea4d41024a2eab7582a10b570c469f0fa45694a9c53436365b0e1",
    "monograph/checks/ch00_two_sides.py": "d1baa46d0db16c5f66d5043edc06dcd15a298aa75aefce5a5514733f326a2bd6",
    "monograph/checks/ch00_two_sides.v": "860d48299ee0ce9e8e10eb5548a83de32a3e2abdf6d56b3fb7b43292d187577a",
    "research/frame/Chairs.lean": "5fb4c94307e98351bed1a71879a458e9169dbc9fa49012d056b830eaa36116d1",
    "research/frame/Keeping.v": "1c0e5b76b9033b02586d5ab4e84f79569faf3ac5eed766bc90441bbf72a49049",
    "research/frame/Spare.lean": "a4a4c42ba534175e76e2133b526da51f8f6e83209bdffa7c3afef69e5cc2934b",
    "research/frame/Spread.lean": "974136cd2833305ffb9fb82b36f6a084398877173f9ff3b7b7fde9f191980bf9",
    "research/frame/check_keeping.py": "b0c5e851f0df9edddcbe1eab16ce180178380f2ae71018dc21864bf551b3752f",
    "research/frame/keeping.md": "8169215f003d27a05b0d83fbdf823ce82d2003a2a0654ac514d9b063e23f97a3",
    "tests/test_keeping.py": "aa65a78f4620803043cfd0bd19c39fba85a068db005edbdf3889798d4fe6be81",
}

KEEPING_SCOPES = {
    "L-P17": "a9fc676959c90f6fb44cba61e2aed368fea5cfb34088b5555a631239d1a68a41",
    "L-P18": "37dfb8b7f5d33c1cbcb2dab429c83b08fedeba01e43ffc1ce4c7fd21a7e87dbd",
    "L-P18a": "1af155a5102edee6b81b622acf53287997467bd1ab47335d7a81a02c2f13f934",
    "L-P18b": "3b0561854b703af32e71d5b90386f1fb1bd49896b70a9919d5870b9d77fc050c",
    "L-P18c": "f58f3b23b4c00b73c689ecc4b9d1a17662be63bb59258893010e1ca1ebf29ac4",
    "L-P18d": "9a1b13ab7b8eec8f3202486672a1462ac09fa39b66af6298249990e45507ea91",
    "L-P18e": "2715de4e53668248c3ca0cb2cb1d0be16c1eb09b4e14d1dacf42b2ebebf543a8",
    "L-P18f": "2d527c3fa1f3c14c802988a3a316de330c5785f4c7633dd3144b88cb6178cd37",
    "L-P18g": "f8b9a3d2319d8227e3987b5e05f5e6bb6a2fee57936941af82b735b6eb3c060f",
    "L-P18h": "3d937d579e2902494075faf41e23a7be6180c3b1fa44134e682521d25c6c4bf0",
    "L-P18i": "a422bca30e599bee08c349a6640a74098ee7b72d902ca0c32faadc7826cfd8f7",
    "L-P19b": "53fa499331694c05766215c040728c16677b365fdc1855b86ebdbcfdf11e0d9c",
    "L-P20": "81e805ac51905e4b064c02b3048273a9c85a6a04504a4eddce09e35c274f82cb",
    "L-P21": "cdbe30090567ec49e18037ae9e5f21ebba6e80f2c95af2d3e9adebcc0ee44c41",
    "L-P22": "91fcc3834dfc72f5150451ecd3b084399b558e5e2913230525966d57c9dc730f",
    "L-P23": "f91f2b66cb11d08bf5ad5618d5a2e583b1e23c5253afb55cc071b9f73f17cb37",
    "L-P24": "805176b30cf5740d5519c73023394da28e540ff33105a15d9ef25a052669cf9f",
    "L-P25": "a6539f6d1c7a8f98222e26f4b74e4a7451123665178c2e57f9e132fae5dfb2b4",
    "L-P26": "e0394e3e6bbabd192b98345bf66b81bcc8535278c9f01f7872a6426ecfccb6fa",
    "L-P26b": "8e5bbc2dd75518723cffd19f30ff0d4552b37d7ab936838c90c00a352f3340b0",
    "X:thiele_machine_math_spec:spec:pt-room": "0b85b003f28a17f68423e95f1792185f2a10b32af8cc034af3edb99f66d4216c",
    "X:thiele_machine_math_spec:spec:pt-kept": "e53de17e12a3f7ac0587eaa17dddd04ebaa00550f742c7b611ce0eeacc0f55b7",
    "X:thiele_machine_math_spec:spec:pt-any-kept": "84f618128863f99b0ae6a1bb3f9e6b6aceaec4a8a3cf3dc6f0223b4994a81706",
    "X:thiele_machine_math_spec:spec:pt-kept-point": "3e541278405e820a0d1ebfd6a11f89e397eca5d3b079806ecedea7ce390065bd",
    "X:thiele_machine_math_spec:remark-after-spec:pt-kept-point": "a47f4234e3ebdcf561d6c3d30395aea0eaaa8d395b43c6fde619fa8870bc3da9",
    "X:thiele_machine_math_spec:spec:pt-thesis": "1cd290139d50aa961cce2b101935fcec08707dac5c4ed32dfe9d6aeca0e2dcbb",
    "X:thiele_machine_math_spec:spec:pt-price": "ff57af0d09ffb686a4feff5f402388bde7dbe3444b40938d41470a0c2c3af430",
    "X:thiele_machine_math_spec:spec:pt-thiele": "a1f49959bbecef164d2a30a8a694c0d2a60dc8c3a3eb03c716ecd415fc9fb6c5",
    "X:thiele_machine_math_spec:spec:pt-latch": "5cb62159a253fc20665eb1aa8e5d5be3b8e493e96bcfa59adc7ea242499ec6b2",
    "X:thiele_machine_math_spec:spec:pt-every": "0382cb4f51e0652862043cfc2bd4836a8651fde3589b9d9a8588b7d25b403ac6",
    "X:thiele_machine_math_spec:spec:outside-room": "21a99c22ac67fffea56399826612c881c4a4a48c539956e0436ba8718ccc64ff",
}


NOISE_EVIDENCE = {
    "research/frame/CollectiveTrial.lean": "915f8bb0eef7e7aac69bbb4871e4455e9053818af07fcede056f25b2f767c927",
    "research/frame/CollectivePaths.lean": "8d9dfe428f6d96f76823305bb15ff23325d4e14751a97c8bd5c04c8310c2bd8d",
    "research/frame/CollectiveStation.lean": "06bdd02decbb1232eb0f84adbfd55ff4aa6cdb30c1f84f6070e2965ce2c40669",
    "research/frame/CollectiveDiagonal.lean": "23809362b2cd36231fa20ef984b299cae7682fd621170c8cbaccdcf1b31fb262",
    "research/frame/AgeHistory.lean": "8c78fde235ae60e0fb0300c0e8cac6130f9e4f90554681b2ba508ffae9403b51",
    "research/frame/CollectiveFinite.lean": "6d7474890a952f241c52aafc6f239e63ed3c6ecb8f398e4d77d76efa2dee7202",
    "research/frame/CollectiveGain.lean": "69e01922d7470c3d87c16ed11f2879250a363aa9cb7584c12b703aa68630bca5",
    "research/frame/CollectiveHistory.lean": "732da3d1babfcc3c6de248166ecb93f2c9331450305b9b048b2b28a936c090d5",
    "research/frame/CollectiveLayer.lean": "2a6a46cad6d4d741d6e3e2417cffbb0a92a0851fee78f348930856710ad19fc3",
    "research/frame/CollectiveOptimum.lean": "78139a7da8dec61bf04485286a01d34546627e1ff6ab1f5952271fadbad2d10b",
    "research/frame/CollectiveLists.lean": "0c6c62be3b330d7f241ab6d3b592accb182a5de25fcdffcd8d5a36ceb90863d8",
    "research/frame/CollectiveWires.lean": "0f38ecd10730b5afb2d37e3c3b0ae866b7abbf0c171ada4cfac7969d4890951b",
    "research/frame/Majority.lean": "adc02de40ec74671b96f58711ab0d85f672f21f0f18e826343c17f2d83d43035",
    "research/frame/CollectivePort.lean": "3ddad5bc2363e8d0fc065da32b541bdd9abb6c3bf0a57bce2c64bfd434e409db",
    "research/frame/CollectiveRank.lean": "d4bf2b1f3f8738e104d041da1076a3a8763dda1663fc144374c1aee2ac2cc576",
    "research/frame/CollectiveReadout.lean": "d0c65ebdd88446937e3da1b30a2de0df8ba2817828f5dc449a22618ac10157bf",
    "research/frame/CollectiveScale.lean": "62618873b341181479c0082349bb7a277a7d0c6b6adf5d8c9d25ad68f54ad7e4",
    "research/frame/CollectiveSign.lean": "c54bccd7a98f57e6e9f97751fa638e6c9ece6c92106d18cb3c66f24c655c91a8",
    "research/frame/CollectiveTilt.lean": "9a41c5c22fdc73d222b187c2e77a40f7ac7aac9309466c5de770d6904651fe41",
    "research/frame/CollectiveWash.lean": "8d58b47172cfd32b460865114f2a3d401fa818a364a4f934f80a1abb663bac7d",
    "research/frame/CollectiveWindow.lean": "bd0b04693136ff52f609d59c797a7ff23ee1345d4a3551e6292ae07152188045",
    "research/frame/CollectiveDepth.lean": "5c11a0ad1ff69b862c052420012b1ffcac81aeb4df468411630f6814f3a9dd53",
    "research/frame/CollectiveRate.lean": "5a7941428e4aaa7587fda09561d9d2022086a5eea167e5536c6feee9bc431dfc",
    "research/frame/collective_rate.py": "51d3a592ff5b8c0231e1a407afbd453494228d97320c78d247894deb2104a7ca",
    "research/frame/collective_rate.md": "7ec9b2671a99cf559782684e5607a7a76465be3e2394c95e0cedcf0fc1b7a8d1",
    "monograph/collective_rate.tex": "f0bafc9e6a8962f8197d3805e0ca86f6a5c212357ec08b0663b8e2c579cf91f5",
    "tests/test_collective_rate.py": "8dd1f8b7415c44bd7b00bdbadf189bfa1fd58b4f250bbcc4e58d94d28dd8bfdf",
    "research/frame/check_read.py": "c666990cbb65118b5c3dbcacdb00369e2a77ce2bd3fbf8b7ee53be41832dfb69",
    **WRITTEN,
    "research/frame/check_signal.py": "75a15a6e21ed97ce771ae88454de428179606d6d4fca4a21a4989021eb6b0607",
    "monograph/noisy_dial.tex": "0b240fac65b1b341388f865310ee83fce5e9d8e992a021e781a2f25a6cec97be",
    "monograph/crossing.tex": "ede6ce70f9a68056378722ccabfae11fba38c363e7cd016558f3d8b1b9ce108f",
    "monograph/mixed_delivery.tex": "3a153949d5f440a0194d70820ed93870be227dabe3859cfba493eba9554d7047",
    "research/frame/check_noise.py": "cc0750af5a359852c30d2b45e9266a10c2f28036b48036e0419a2e6ddba768f6",
    "research/frame/noisy_dial.md": "0b293bb7176a5bf0dabd355eba80301e5e11bb9023ccc7c19b27e6092da15947",
    "research/frame/Crossing.lean": "dad6cb849dabf5689f94c9fa839010e32c858eb4143f92422d6402f0c6ca8eab",
    "research/frame/ForwardDial.lean": "ab685aee213d3cc11ec4e2af7216fd3ce38c18187a0334a0807bcf6767d9ad90",
    "research/frame/MixedPort.lean": "d441af61e50ef6cbee4ef269e914dc99e63ae2f9fd882c453afd3f79c70b56c8",
    "research/frame/TwoDials.lean": "6be863892023dc3c66f16aed490c5dbe7c31c2f62dbd316540c7c6753f21b317",
    "research/frame/WireBend.lean": "ac3fc84f9bcd081bcfb35e192694e48f8bac12f5ff352545a57cb18456fa0703",
    "research/frame/InverseGain.lean": "cde936c20513f769da8f04fad44bd200230db2a288389f63d0e1c8852eb57af0",
    "research/frame/ShiftedGain.lean": "fabb805a596705b4b96fd0b42086e348e7d198baabdbba1e9391a77dbafcde69",
    "research/frame/LogGain.lean": "bfb36c9f955ebd7b5bd85174afdf1747363609104d6ad7199b75ec6fb5f6e1c3",
    "research/frame/AxesGain.lean": "3bf063fd2effdb2cb669f1056f5ea326d507dc1f56412089014192474612f3a5",
    "research/frame/MatrixLogGain.lean": "f0331e7f98fa47c31c24ff8812fe9a06bdbc3f0e07223682a02052e567ea1d8d",
    "research/frame/HessianGain.lean": "5aa2519754bbb0bd51dd07b6ffee2f243f41638ecac58dc60193f5a1738e0003",
    "research/frame/TaylorGain.lean": "8a4379c01843fb708376241f9eff61e2ef977fffca89ce96bf6d96355d4015f7",
    "research/frame/CrossGain.lean": "1a39f1d08e109df0e664e887cbfd0cbbf78bf496a80b35692750b1d449506e3a",
    "research/frame/CornerGain.lean": "b40df8a915f5ed65f3afb5ffb8a4d2c9ba2342dd8d27fd8b5e272674bbea5659",
    "research/frame/BridgeGain.lean": "3461377d554f782ed795781f4757d3f1305d8e03912959d538a7f13ad8af020c",
    "research/frame/TraceGain.lean": "f6e4d8f7c1791c335b2e3ca75db10428bf53f27ded7a8ddb06a62d6107a3009e",
    "research/frame/SignGain.lean": "a0da3572db66563b57fb74f658f99c2db82408ffc0caaa0034b709aa7bda9fc8",
    "research/frame/TransportGain.lean": "e85120424882a72471df890c284a0c37a07e01f40848461bfa67fbe7c91d9533",
    "research/frame/PinchGain.lean": "9697b9e9159ebdf4ea7bbc81ae88f2034023d05d2c06034852a05cefe52ecbbd",
    "research/frame/PinchOrder.lean": "2262791accefa9e26a8934966f3e2be0fb3cef0e3999818e4ac7d0a330818a73",
    "research/frame/SliceGain.lean": "65897971ed4192ec4666fba9244b0c0a3c42ca564226a582794183841c895a68",
    "research/frame/ScaleGain.lean": "ed5d14c15744516c2e7fa39150c2239077dd19e9a4e1eed0f337ad0df08fc259",
    "research/frame/BlockGain.lean": "8ecafdbca32b24d432f10fcbb5eedcc335a8fbda5f6b7efc07adf5563582cd19",
    "research/frame/TileGain.lean": "f38eede0659734bafff393122e7dacedf5e55cd5fcce1470c2abd491725f5365",
    "research/frame/WeightedGain.lean": "eed1ee8c555b8f49168d37efe21712045c1d58591838aecb0e83c35b42762fab",
    "research/frame/MeanGain.lean": "55b992e0f159169312c4d39855248d3eef2fd19884f63a7489b9e1b7c7e87649",
    "research/frame/JoinedGain.lean": "cc9a2209ff55819aa70fc684cc4071f80d5292c7333277b693efa830f38f81a7",
    "research/frame/CornerAxes.lean": "a30922a0ef428d114b9a17f0c1723405eae071a93617b6375dcc16262c2de8c8",
    "research/frame/FreeCorner.lean": "1610f76d6ba5834ddad306cea240859717a33ad9b649c94806c9f7580b6c8d64",
    "research/frame/ContinuousGain.lean": "d65a9f262bb7c1592cd2603de83aa918a45bcbba4ec938a6420b2c2842d90c15",
    "research/frame/ClosedGain.lean": "f078b0dba43ce39f78e5016cc520741971db06cff41102c43e1b42e6ec66d76a",
    "research/frame/TraceTotal.lean": "2061450c258bfa2d76ea112f18590df39ecd40232b6248051fae75cf53e0c3ff",
    "research/frame/BlockEntropy.lean": "b11ea40af9d33f8324fb54b296d667370ac0f80ac6d08f7e12b47d56e429e4b4",
    "research/frame/BlockEnergy.lean": "b2e7c9ab4663d90a8f6e647c517db5c9ad37de9e416cd6a8f8c4b165454e77f7",
    "research/frame/BlockStep.lean": "42b589a477015c55d557d31e03d48c01c1285fa0539ac8ed99f49137a912a0aa",
    "research/frame/WireScalar.lean": "95ac8dff386d60888084395d4b7d75468b90558ac9886faad0526b104c93100d",
    "research/frame/WireBase.lean": "54b2a616f3d2cebeb607a500b598d9691feba8cf4552a088ad46757463872c41",
    "research/frame/TwoCopies.lean": "0a01400fdea73dc5a7965532f0e66d735bbdf0f66d345d6a392dea9cf403aa9a",
    "research/frame/PauliBuilt.lean": "73a0bf8bba1c0fafa7b47c404de3a9216ad0f3941e7f069ee33898345eab7c1f",
    "research/frame/AllWires.lean": "7a2b597e8df67b2591050fd1778e3e1fac614ab658c67dcfa85ab0ba2d53fdee",
    "research/frame/TraceWeights.lean": "332beef292316fca38877dfb31b486e35e76a3bb00a62776556edae5b1651c58",
    "research/frame/WireWeights.lean": "c1be2ff3957377f63c03300adeb910b1a8f0c981017be30a0d03687c9649bdb5",
    "research/frame/DialWeights.lean": "36507213faf7a761a5916fa350e2c3cfbe6b688b1135fabc6c15f5ed2b0eab56",
    "research/frame/TraceSecant.lean": "b75f508ac69192962984fd3dcc540792fbf5b26993e11253b5c642945d461f0f",
    "research/frame/TracePath.lean": "9c80c3128fe6a0bea59c413abcb01ff19fa8f5e2a27c73d270d9f74f8c21a27b",
    "research/frame/PowerShift.lean": "be4d3c8f948faab838b1d3956238d555f84db68ef0e57b2390f638210a5c0caf",
    "research/frame/DialPath.lean": "365a98a905daed40fc9870d352a9900dfe5c7b467197be8cea1905dc68f8ff02",
    "research/frame/SortedTrace.lean": "9ab3f0bf64362e7c4b2ff857823c2ce226ae23d842c53a77532764ed149941c5",
    "research/frame/WirePath.lean": "6c5bcc7804dc2f1ad6957f667e6cc9ebeadb448b054a99b22565f56ba79ac334",
    "research/frame/WashSite.lean": "c2d327daa1a336f9fc63a063485d0e5dcf568a3a8a833ae3dda9079c13a596f3",
    "research/frame/BlockSite.lean": "2c3003a17bf2bf52ca100316ad788ec25c196d6a055dc8b7d53a3ee136ed3264",
    "research/frame/WashProduct.lean": "ddbb396ff2c3611f746f4bc4b34cd7da8aac12b4bdcd8cbd1d38ed44e9337d97",
    "research/frame/WireNoise.lean": "f5bdcc058ebb614fa254c83bfdb7b546d7fdfadfe50c2bd3878d3a3c51cbfa26",
    "research/frame/WashClock.lean": "7d9c15ce5cd0cf14b9e4b23f205f7a57cbee5bc016bb3188d1015244e4521a20",
    "research/frame/WireBounds.lean": "ae4ca7323783b0ce445c775194a002585223aa6b12e382ee1e8fdd6f4e6dd9c2",
    "research/frame/TestAxes.lean": "5d67865a7f63f71e8dcc7fd7e4ae9b032bb71f102597491e7cd002fd45b22b10",
    "research/frame/PowerOrder.lean": "36f8f9f8d9b72ec74be5716014d24752ef46e43b2a935210abd2dc56106132ee",
    "research/frame/TestPair.lean": "4c6b2a7905dd8e0a8d4eb326374828743f9e575343d0c50fb5e9f503470d0613",
    "research/frame/WashLimits.lean": "1b0b433c1f5c3ffda062fc1e47bf408c2f20849e52399f8d1edeb4067911e8f7",
    "research/frame/WireGauge.lean": "5496dda3b7bd296b232c66445aa37fbfd18173bf6166874e1c5fa7b5e8bfbd85",
    "research/frame/ClosedWash.lean": "06a11931381e9bc30b671e8409ce8301fccb5448bd6c09b10beca13102bbc30a",
    "research/frame/SignedWash.lean": "15d43c94dfe07064175e477d49c838cad418cf06930198ebd4865e6c601dc4d4",
    "tests/test_reservoir_noise.py": "2f41ada0ad98c91b7a75666db98b430bae1c419cb02cbf7a30308cebf392762b",
    "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
    "monograph/checks/lean/lakefile.toml": "a4bf8da17d2a68aded91c526f864899f95afe8174a6fb213aa6548ec60142d41",
    "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
}

DEPTH_EVIDENCE = {
    **NOISE_EVIDENCE,
    "monograph/reservoir_limit.tex": "49576226e3632e36d2daf0ee4eeb0288bdacf8eeec54f57643bad9b610acf7b9",
    "research/frame/reservoir_limit.md": "beee85c7ea19d6e752955f3d6c16d5706a7dd9bcfa48af0516e8f0c0067bda89",
    "research/frame/check_reservoir.py": "ed28745e0ad8b088cb0bd158a6222f4ae05715caf569b2558b95237c64981855",
    "tests/test_reservoir_limit.py": "cbf0083822d29e4bb638390a93924f8da850fb6a11b72c9aad001b37df836dcc",
    "research/frame/TwoBudgets.lean": "47b6553e0634a1dfcd3d009623ff3e6f3d16d367399628738a65e281dfd4ef02",
    "research/frame/ReservoirLimit.lean": "fdc45730bc004da30d5c012cea5288e1c90dfbdb868d3bc523ca67407c19ca8f",
    "research/frame/PortMoment.lean": "632a93f120f20045e58dd3385e69d7d259fcce68770e9b1a5313a36d8850716b",
    "research/frame/Ages.lean": "e0ffad0909f1f2c625fe4d5e1d7b5d14a77e3cffc7831bf04f00f1a48299de54",
    "research/frame/AgeRisk.lean": "761d25b852aeec2e7071f7a278181f3954c7bab3a8126efb1e68b3bdbf5053e6",
    "research/frame/AgeNoise.lean": "494319d5089a621f9940055764015d71f170dd0277e9bceb354555adcceb0ae2",
    "research/frame/AgeChannel.lean": "b82258010e9df58463111dd8f2cc2d18350aec487cf486a67aa87ec2b39851ee",
    "research/frame/AgeEcho.lean": "3580ae5dc7f3d7edb85389f1d5714fbce7b2ddb6460510122b988c9dc27d03c5",
    "research/frame/AgeState.lean": "7807d09e097e86650637ee19f46ae9c8e9843f31c0c8a55ef5450c81a869bb4a",
    "research/frame/PortPower.lean": "e5598983c6343e11f53911c787f23efeea23b199d8151a654010c14c44994c9f",
    "research/frame/PortHistory.lean": "cfc8249330f5362e34f09843c3d9cfb7067b3a3e7fa3a4c821293f0f30b4a941",
    "research/frame/SuffixRate.lean": "823b981e12909357454acb87356901ddcdbc805b8617ae3ebba97d76a8a4217d",
    "research/frame/SignalSize.lean": "d9956afccb27ec7608aed8f19c9da0e559ce6f4e29b3cb4f926bd662315e301d",
    "research/frame/SignalSigns.lean": "81b72932beee9e3648fc916a4c6d86b919b55b7a90e88f52f756b54d8bfe0f58",
    "research/frame/SignalTest.lean": "98d9c8e9f16273051898c950924e18c16770560900a7737565e3889d5171b487",
    "research/frame/SignalLoss.lean": "3a5112d0978fc1b20f6f5dec114bfb553ad1918c2f928886607b5af34a63d0e9",
    "research/frame/SignalStep.lean": "caf1d6be2adaae8ff4ecc2b106682d5f07bf500605667a2ac69768e0cd90c7cc",
    "research/frame/SignalRun.lean": "aea7d3345b44083e62986bc404970dc2c9db9fd5ab6a18a0aeb4eb6f88d25079",
    "research/frame/SignalDelivery.lean": "69629e8a0acd5b54b8e62995d20a62bf7d03fa8692c00a8c12a6ec5964be9dbd",
    "research/frame/SignalPort.lean": "a44a1fc741f06b2316de6465438bc3a052acc083edf29eb835d4c37aa68e7208",
    "research/frame/SignalChain.lean": "16825b1671ec0403ba0a3e0422f1a429bd96d4f9cbce1ff20e477c62d56180a7",
    "research/frame/SignalEcho.lean": "e1b8c5fca6b62f1181d9553b1bdb75062bf0f388ddf32943d880408dc5c96175",
    "research/frame/SignalWindow.lean": "b730fb51755b293928031399883313031702fd09423523a37bf6439abcfc1072",
    "research/frame/SignalDepth.lean": "f4979f36ff64d236f587716d219761f241a784aa9fb2c08f50b3625fb3bf7977",
    "research/frame/SignalStates.lean": "d1175db4fcf5b4fc61cca4a4bd9c8aca5ab92ec043f22cb54ac3732eb0634834",
    "research/frame/SignalExample.lean": "52eccaa81100124a3690d23ad7696c957ef4099408c5c9a7220061f2c2ba51e2",
}

READ_EVIDENCE = {
    **DEPTH_EVIDENCE,
    "research/frame/SignedReserve.lean": "729b83a849ba5ba88db036e2e0042aa07daeea4b70b5b05aa9c4920bf0feb1b7",
    "research/frame/SignDiagonal.lean": "637af0e4246148009dbbcc35bf4179d76552059b385eebfb4f163df6e675e4f6",
    "research/frame/SignCancel.lean": "0a90a177532e5a7caf8209881add3705b7ef3d44ff8c6273c6f39402defdc20b",
    "research/frame/SignBoth.lean": "da80560440ad0e4ff0b398c97273cd3be180c1e15cffd515bd612da7e80509f7",
    "research/frame/SignEight.lean": "facc33492eebd77db2fc5ea86fe33190b314730cf20cf5943511f01a5c7d44e9",
    "monograph/delivery_ages.tex": "e7c36e065ab673029c408ea6d0e27e63c10e64e26cd9d60cc9e124d8e804fe18",
    "research/frame/backwards_read.md": "d37f41229cbe980817fb386390821b96fc39359afc25f93115f620cd02eb8f1d",
    "tests/test_read_blocks.py": "7cd9be4bc7323c6d207b4215ce5e924d77a29bc326a32bce9fdb673ee39a487c",
    "tests/test_mixed_delivery.py": "fb0e7a1ba0c6eb6e791ab090c4ecfc16464eb2422a89646cc07e49cb4c4634d1",
    "research/frame/check_mixed.py": "2bc8b2213d4c9a7f7bb0e3fb0119b951642514834cc51f015a56e0b22d985393",
    "research/frame/BackwardsRead.lean": "4deb7c3910a37a95cfa6fb377e88aaa1c4d41b26a2f1ad0be366b737a2a31e91",
    "research/frame/AgeRead.lean": "a2320f0b46f35824f7886cbcd469e2a0063cc0a01302d1e5e4897e71d51966ee",
    "research/frame/AgeRate.lean": "0f2e6c083ff268e4cff4a81f2abc4949b5a0fc8c36f9475613e3879fb47cd214",
    "research/frame/AgeFlips.lean": "1a616e89d6c5e14a54d015b32e450f2f70d735659a9c923736bc7f498fdb6872",
    "research/frame/AgeShift.lean": "821a96ee754a3cf6a2424d3d1f14b3ba49e7a752eb682a12adfb91d27c86b70f",
    "research/frame/AgeVotes.lean": "9de9f3aa6753adf1aad6fcb1f661fd6c91fc1638ddf91bb568da5a405f90d55f",
    "research/frame/AgeDepth.lean": "942921c71d9d6d6a8ac70136ec2be9e3345b94dca4d210dc6faacac757ca3196",
    "research/frame/AgeSeries.lean": "af676fe2386f293f4f22bf9326188f3917850616e690ed0695140963428a181a",
    "research/frame/BlockRate.lean": "f657b0262a0cbaa32d66f5bb1174b6c5dd2f4876339db479107a5e32b39e3654",
    "research/frame/ReadPower.lean": "0a5461894eddebe1f24abd8b7482f59cc41f61e456ebc0b5693693bf74561c52",
    "research/frame/ReadDiagonal.lean": "250bbcc5b21efedbd4509dff97ee90ed3cf167f35f4aa3c048b39f1469a97605",
    "research/frame/ReadTensor.lean": "ee68873af5c457251ce672e322968faf080c2ebfe3a44ebd2c120a49ea00fad1",
    "research/frame/ReadDiscard.lean": "01b88720c875fc3df0c8e5143a0721574383df9c00bb2fd077589691333dc426",
    "research/frame/ReadAllowance.lean": "81c0f6ee3db8ef51bcf622f8a25c12b7f0b4931471690b00256a4d50c527de3b",
    "research/frame/ReadPrice.lean": "6d1410d1f986f6bf6f2ed002e2af5a021dd8e5bd90f2ca853ebe84d77daaa30b",
    "research/frame/ReadPair.lean": "bfaffb70dde79b6a3dc2faa175425df8629f3d894ea89378d0a8dc14da0fc31c",
    "research/frame/ReadLoss.lean": "b2d9c2a40af02dee571ba673a0c00c5cb69a602a1221725c66eabc223f3dc2cf",
    "research/frame/ReadBlock.lean": "12aaec9789f95b01ce0d4dfdfb896f856892ce346dabc678e8489c71a6684169",
    "research/frame/ReadStretch.lean": "7ad05475b53e69fcb98c0aa01026e1d46c69762d6ffaf406bba71eb389fec9e6",
    "research/frame/ReadWindow.lean": "ff36ae87d0d94e8ac38b66ba9cd621b5606521fca23e5ea41804e3ff1c2aa53d",
    "research/frame/ReadDepth.lean": "49d02faf12bcc1a2ed8474aaf049d4acac2475e2cdd0665ddb45e0c5ce057292",
    "research/frame/ReadStates.lean": "ffff4d11a9fdc55b5084b717e5a59181d9ae44eeefaa02945044226acb2113fa",
    "research/frame/ReadExample.lean": "049733bc4f00428a75376478dfa034ea2736e3e90da80be167bd9e939ffda86d",
    "research/frame/ReadDigits.lean": "95985acc0aef1ccbdded225abf84a6530313cca8e5cf83fb413d002b0a4a98ff",
    "research/frame/ReadCoins.lean": "8c24d5a221b581c8b7a497ea79f560040d634cba88891109d0e8b3dde34b8949",
    "research/frame/ReadSixtyFour.lean": "600556ed374884d799a6b1ce31785937ef152ef64b32298f6f9d333987bf43ac",
    "research/frame/ReadBiased.lean": "e2ae98f31fad87993e9d352ca417ec30f864d84df3de67a729bace5836970fd5",
}

SIGN_EVIDENCE = {
    **READ_EVIDENCE,
    "research/frame/SignSlope.lean": "756b83e957dad3eda46cf4ecdfddd2acbeaabc34efee20327bc7bf8b2dd615a9",
    "research/frame/SignContract.lean": "2ce9faba0d2a5f737994fb43f5fbdb7db2890181a33eb7d9abfe3e4360afd73b",
    "research/frame/SignMoment.lean": "700ae67db8c44a9a3a2b0141dcb9fc7b5068175012a36a44364fcd28e7a47a72",
    "research/frame/SignRecovery.lean": "e9282c97f1c0fbc6879f412fc47df57de907e5a9db7dbc62fe4cd866f7c95f60",
    "research/frame/SignError.lean": "de2f7c35d643560280db9a7e0df3ae3b3537a908e059742ddb3c89ebf1cd6c94",
    "research/frame/SignPort.lean": "53c6a1a22e3412814881f9147b37fca1aaa18448e364d455c54658ac3f185f3b",
    "research/frame/SignDay.lean": "4636e66e53a4aece8b9d762f7b54d3ac8858079e84e9654be8a628eb46587301",
    "research/frame/SignChain.lean": "de12b500217657a6247531aef004afec14421a84b2e35d8a934c40346e120722",
    "research/frame/SignRun.lean": "07db72fb90b73be7e16b1b59a16ba7028a096aee4c2f067b216b69e580b93d69",
    "research/frame/SignEcho.lean": "19a3348cf369fc8702ae8ed4a2da80b3952e4135d3e84c95dac6ea31e1b04f33",
    "research/frame/SignHistory.lean": "d8880e1d7871722733b39e8615804ff3bba4351ebeff0749e265743bdbfa16d9",
    "research/frame/SignRate.lean": "7baadc501b5db4a97d75af9c7b0c70cb116aa2cb50b91e828c5556aa0b00f548",
    "research/frame/SignUniform.lean": "547d99cc65340601d8efec99270a82691e81b0685320099e708906e10848ff91",
    "research/frame/SignExample.lean": "0d568f9f356f3f112ff9f5dae06118f7bbd33db10b667cc6dd730e8206c174f8",
    "monograph/surviving_signs.tex": "c53b6765d7ebe16bb409a46f9b00a6ca45578a9023a34d395c59dcab6ca3cc19",
    "research/frame/signed_reserve.md": "be7afd82bd3d08371681a09aacebb93656862123bab6a8fcbc8bfa66002b6fd4",
}

JUDGE_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/check_judge.py": "b8a1d91f92ace362cfe92ec18249e13376c4374712eb03bcf7f32a16a792eb3d",
    "research/frame/Judge.v": "f06eb55ce9166371cc5380716d26513fa5d306b96db56381c88126118051aed3",
    "monograph/checks/ch18_fees_and_walls.v": "6e25b043b029a0e4290e84d03e7abda915e54088d20e0df43122a55cb5a6f295",
    "monograph/checks/ch18_evidence_cost.v": "aa9c9305214c2d0455a86e853fe0375f59707a9db47762088b8b0a00213607fe",
    "monograph/checks/ch17_diagonal.py": "78cacab46c6f5db8aae7d52246824f66e9d24b991462f861cc727fe7f7cf857d",
}

REQUEST_EVIDENCE = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/check_requests.py": "e48ccea018eb2a0946f7cb7b0ac23656381736b7c3b77ba32dd55ab2525ae54f",
    "monograph/checks/ch16_twenty_thousand_programs.v": "6a8e30eb55bd957ca75bad8f12cc4577a8288cd85457bab19271b1ee0925ec0a",
    "research/frame/Requests.v": "fb424b2fc87f48d1c41803994c15cd4df3df55478f375d268dc978c44356f0aa",
    "monograph/checks/ch16_reading_the_box.py": "889b7246bceb1809028d614c757af171a7f1b86b21d07bd1e437500c8b34f10c",
    "research/frame/Judge.v": "f06eb55ce9166371cc5380716d26513fa5d306b96db56381c88126118051aed3",
}

JUDGE_SCOPES = {
    "X:thiele_machine_math_spec:spec:other-doors": "924306fb3eef6045291a9118f77f81c99a60be54df21aa81490bea8d21e3e165",
    "X:thiele_machine_math_spec:spec:no-new-computation": "0376351bc0c3370b07b8c98bd3f935f4d9fc3c0716cf2f42c11ced141c067a75",
    "L-60": "10c748a9eac4159d437cb2a8a4a2e04ef90cd65a507617ac594aab08a209cfaf",
    "X:thiele_machine_math_spec:spec:no-autopilot": "4fb7468bb2c5a2e1ed3bfd4e26367a9035917d9b89037de380e6ca57093134fd",
    "X:thiele_machine_math_spec:remark-after-spec:no-autopilot": "0de01b93f5df220f4d63a4fd2875c4d788838edce4d062524136ac549049d0cc",
    "X:thiele_machine_math_spec:spec:not-unknowable": "5e54d5df3730d65d42e9f6a07aa70c39171fb8c3eb96e013481be0ada5dbdcec",
    "X:thiele_machine_math_spec:remark-after-spec:grounded": "21cc180e70d3d08f1670e9c49673e22ee3f909df88d3a3953cebd2d47731eb7f",
    "L-60b": "016a526859b6e8e3633506668930b55c511a85ac57ec13c6441547aac56bde62",
    "L-60c": "e8531def4a0e4f2f63653a9e326dcff6da8f34d369a09974023ee95e79b8f3d5",
}

WINDOW_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_windows.py": "6169a914d4614ca2b3fa8ddf44aafd3f9041a5e086b91a9b2d6e57dcde8f5cc9",
    "research/frame/Windows.lean": "e5de4853aed7827c7aa3a3525b49f7f59848f6b0f827b9076ab9570b9da43aab",
}

WINDOW_SCOPES = {
    "X:thiele_machine_math_spec:remark-after-def:thiele": "1b8df17e893f08484072b707c7e84734d72b0637e3fdb7feecaccbcdd51ba61f",
    "X:thiele_machine_math_spec:spec:projection-account": "af120138dbc3711d01cc2e495e57ab08dec7afe213163e434b4f8ecc63d2426d",
    "X:thiele_machine_math_spec:the-same-input-output-function-with-and-without-a-check": "ec193b9d2a40d301b9dae5716302d9d02c05f2cc83da951a9947b4864cb87722",
    "X:thiele_machine_math_spec:remark-after-spec:hold-off": "0b3124d4e37e21e3d6e3422bb522452b5ff4031a0658e52ca0bb29330ed84770",
    "X:thiele_machine_math_spec:remark-after-spec:reader": "686d1c657c09172f84d7fe4f1068c4b8287ca0fa4981c4479c73dbd0ed3ac83e",
    "X:thiele_machine_math_spec:remark-after-spec:album": "d0a25e79a2a9918a6ebb491d4d7989cdcbafca7600f6afb8c46a95a44e23bf0b",
    "X:thiele_machine_math_spec:spec:window-not-claimed": "fbdc24305a01e9518fe3a35c3c21b935d61086ff897257df65f59cb488395559",
    "X:thiele_machine_math_spec:spec:sheets": "b67ef1a1af4e79ee87b2516456024752f149367f5986a8d6613160ac8e496a16",
    "X:thiele_machine_math_spec:remark-after-spec:sheets": "e1c98236772481906f9f4ca130db60e5496cee7ca7d4af968c09fc20f48e092f",
    "X:thiele_machine_math_spec:spec:check-merge": "fd70e1cb843deb989a6d342ee8bd534e354607d80ae07a141dee9c2636af4f26",
    "X:thiele_machine_math_spec:remark-after-spec:editions": "f5adf3eab32f0a2157454a80ef7e159967068fa354e90385c00853f1344b73e6",
    "X:thiele_machine_math_spec:spec:chain": "c365dcf55d907fe66ffbbd5c0159b8c7149e032f39e32d2d17943aee040fdcfd",
    "X:thiele_machine_math_spec:spec:diagonal": "4419006f5fc4030b5aadd8bbe4476edc344b6735ae53e21da63e3deea059ca9b",
    "X:thiele_machine_math_spec:spec:orbits": "f1673fbf8f523ffbcefaa1c328d735bc476320ca1441d2f41ca2ad50a2ba5fa8",
    "X:thiele_machine_math_spec:spec:realization": "636aac45c83bf3382a9ffe5f608948cb2301387121fa922b2bf17eda1b2da9d5",
}

DIAL_EVIDENCE = {
    **WRITTEN,
    "monograph/phase_readout.tex": "d71d420cca33e04a52e8a7b010282ced07d783de9ffb528bf9799e509917c248",
    "monograph/length_test.tex": "ebb79894d9e378b87473e1d0fdc4cc25de0b1bd8d28cdfc56ebb64951f9dea11",
    "monograph/dome_flow.tex": "87b6f2a986c726f778454c49a5e1cd6e6fbdd28acd3b6e4a4eee7daeb0e11540",
    "research/frame/check_dials.py": "3d88db58a53104a10a1f00c8b10951b22c041a89fef19d2d8e944a03bda38759",
    "monograph/checks/ch19_worth_keeping.py": "4b2dce6546142b8bb8230791815f588d080f5cac96514a62f7eabee0d9a64dbf",
    "monograph/checks/ch19_the_dial.v": "019cad083b17bd859160dae5d3a579c3bdc910d682e65703fcb77125464bb8e7",
    "monograph/checks/ch23_even_spread.v": "1aac3d17e06b143f12a19063ffe7d9825355c88b96881b206cf4850acd20b161",
    "research/frame/DialReadout.v": "92fa386dde92db44f64f403cab05c9a2a9d412e532d590fb1289b5db4f915b5e",
    "research/frame/LengthTest.v": "be37a4a1ed8e95a489c871b2da9c7b54ab4eb786624f7757c5e8225fad2935a8",
    "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
    "monograph/checks/lean/lakefile.toml": "a4bf8da17d2a68aded91c526f864899f95afe8174a6fb213aa6548ec60142d41",
    "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
    "monograph/checks/lean/ThieleBook/DomeMotion.lean": "1e7194bf60fd98b0cb4b3b45c979feaa469d7bf87531dc25dd6be99ba7d2e0e8",
    "monograph/checks/lean/ThieleBook/DomeFlow.lean": "336cd7a2db63c6f676aae56f3758ee767304ea487a61f290b79c94d276f5919d",
    "monograph/checks/lean/ThieleBook/AreaChange.lean": "30e0ef5d5d2a90a86290e7869d977b44a568e1815acaecbd4e0b1d7943211dc7",
    "monograph/checks/lean/ThieleBook/TranslatedPatch.lean": "23203740bf5100961ebda2e7b05a0d2b12ba309a2f1d9cf8d7d9679769374517",
    "monograph/checks/lean/ThieleBook/MeasureParts.lean": "c40b9675f6537b71a0e6a5005834d646ec62a827e196061feda7628926df4045",
    "monograph/checks/lean/ThieleBook/DomeGeometry.lean": "aa6d2ce1674c59dcf48b6969a9bd7ab3f966f44087b05f629fbd988e4e9f9b69",
    "monograph/checks/lean/ThieleBook/EnergySlices.lean": "4ad245018140d4744e9dd418eb3de813cbe5c1114953135a6f5e20de5d8023cc",
}


COPY_EVIDENCE = {
    "coq/kernel/nfi/CommitmentPredicateAdequacy.v": "f548fe33589b3c3f52398fc20724a67f6661d5384e9948c951a3bfd9f7a078fb",
    "coq/kernel/frontier/ObservationPolicy.v": "9e38b3d63a1b3391977ee45a2af8eafaa75e9b9f32d8eece5210260f941e7cb3",
    "coq/kernel/reductions/GasMetering.v": "489d9e86ad60786578e2ab4bd007a2ea795dbbae3b981957b6230fa51df40c99",
    "coq/kernel/reductions/TPMQuoteGap.v": "2de0defccdfe405b4f1975749f4bc1abd89a1cbac2b4dbb1cc38bc3406b8c722",
    "coq/kernel/reductions/RFC9162MerkleTarget.v": "476218b75ccf6ba1748e5009f1ef9367607cdb36f960358e8ac3494b9e5cc126",
    "coq/kernel/reductions/RFC9162Merkle.v": "f7ba6379d97cb7dbaa69c59dcf4881013b2966407c5322c073943cbc70d7da3e",
    "coq/kernel/reductions/NeculaPCCTarget.v": "12f41b67970d7f50f339101396932b9192e3accaddac262529bee8bdc65d0648",
    "coq/kernel/reductions/NeculaPCC.v": "9cfea722f1769c9e3eba0d87a99cad5faa6c141e2d0494e28145ae32aab80e67",
    "research/frame/FiveEvents.v": "94c64ce7a684459698b286e24d963b288bded2f0de9b458cf51f0486f95dacdd",
    **WRITTEN,
    "research/frame/check_copies.py": "a70bf77872da6708b404a31dc9b20f6c9f7a85a3bab4512fbac86af5fc6c3bd4",
    "monograph/checks/ch18_five_systems.py": "82b2578163fd27a71070258355c08ea2179c287ce60249d14a90f18b98241b83",
    "coq/kernel/reductions/CasperFFG.v": "b2869964a9bb2c1b2d5b52ab1d381aee2234e2cb9c08a2a862c5dd3798513360",
    "coq/kernel/reductions/CasperRecordReading.v": "ce640935afbf578d03bb4855bab01fe6f20dc1a88e666dc61d831c4e0e1e3d58",
    "coq/kernel/reductions/CasperForkWitness.v": "b5d868a8dcadef2c2827abdea6652dd073a5c890e3351b76041c4af9a3336697",
    "coq/kernel/reductions/EVMStorageGas.v": "4d13760288cdc7347bacf085195db4c1f18d58ba3d46c5a1033d9933a20f22ea",
    "research/frame/CopyChecks.v": "86fd67b19a3c7dd6e46d4ff6ea809e2d527f8ec654f315e18275489cba1f2bec",
}

OBSERVATION_FILES = {
    **WRITTEN,
    "README.md": "331f48c7b6fc7c37d3e9816b9dd849cc4e0b03c405824c66974aee5f3d400b33",
    "TECHNICAL_DISCLOSURE.md": "4dfd6ba02da66e63eb0f8f1d229fb4f493963cd487fe8208ff96bb3c0e7120fb",
    "monograph/checks/ch19_worth_keeping.py": "4b2dce6546142b8bb8230791815f588d080f5cac96514a62f7eabee0d9a64dbf",
    "research/pointer/amendment-1.md": "56c83381c65a8e26eac6d37fb23e9604511db2c928e946406e5ef251c72f3cd3",
    "research/pointer/amendment-2.md": "1a31c314f4640d7c482364b5897446aab519df66898af79084fe7572e4baf8df",
    "research/pointer/amendment-3.md": "8c4fa8d99e392d1bedc69dccc089d392a5f8a700561be5558811cf02f0bc2a25",
    "research/pointer/amendment-4.md": "fb198ec580ebf464a1f9dc90e9edbf5065e55e3cdcf1da7c16fccb25ef32b343",
    "research/pointer/collect_ethereum_blocks.py": "57011514eccee6d9d31124bdacdebd91046cab6bc5bd6225e3f174a0aaca7a1d",
    "research/pointer/collect_ethereum_reliance.py": "f3198479d71d891c6d056b2cf7f824e10eac576ee52a8b60cdbb6d874537a53b",
    "research/pointer/collect_network.py": "7a5a2b9623ebcaf35bc5892299a4458b06b35bd34bb10f9caa11afbc621afbee",
    "research/pointer/observations/ct.json": "ef3acda0793bec00d5d635bfe72fc77f0d9e7e916e02c0b759404ad9e643bab3",
    "research/pointer/observations/ct_crtsh_13244925866.html.gz": "63e857532a58d4fbae4d1ace0cf39fdc6771095497c0fd7dc28e34835122878d",
    "research/pointer/observations/ct_crtsh_monitored_logs.html.gz": "5534a8d50fdf45a36a5ab743ab01e19f7910413855e0f556b6368ff80526eb0d",
    "research/pointer/observations/ct_log_list_pubkey.pem": "a284e4ad744211a6636a03c59aca9446ecd5ff2c14d7cb6edd69f7ba2108bf95",
    "research/pointer/observations/ct_log_list_v100.2.json.gz": "89e186150bc317f566218215d08d93493121beb7b5e3fcf60607d7fce0cc657c",
    "research/pointer/observations/ct_log_list_v100.2.sig": "7742fe58502d94b570e3a979a4447bd1b9aefe003e5d4f4364119dff4f46730d",
    "research/pointer/observations/ethereum_blocks.json": "b7774eca64b9dc23d98cfd16a433f1d01e2447be9324492aefb928f2f5f59ca9",
    "research/pointer/observations/ethereum_blocks_amendment3.json": "5fb74aad6d2c3b1894136d69c7e39567ed08f02656b62851733c607097a19324",
    "research/pointer/observations/ethereum_reliance.json.gz": "8b06350033036c5136106f96dd2a88aa6e3ff63bf9f277291f99f50e732d4705",
    "research/pointer/observations/ethereum_reliance_amendment3.json.gz": "809d0f132dad78a14602c64e42de28fef4ab6b33c782101c9172eacad67da31b",
    "research/pointer/observations/ethereum_reliance_blocks.jsonl.gz": "d32bb89a934a9ba2c7853fb1397105fa22787703cbf604feb56c7621bf86277d",
    "research/pointer/observations/ethereum_reliance_blocks_amendment3.jsonl.gz": "e7b833691b7f820ac1b3cdc88f86e48d6cee249b09499c78a90275048728f195",
    "research/pointer/observations/ethereum_reliance_decisions.jsonl.gz": "fb02860c0094c4b2dabd908a99186bdbaca9f7736aaaf73294a30efe14532a9f",
    "research/pointer/observations/ethereum_reliance_decisions_amendment3.jsonl.gz": "f5fbd621d70b8a0fac6ddaba814f0af18a6087c780ef5109f4b9ce21a92fed8e",
    "research/pointer/observations/ethereum_reliance_samples.jsonl.gz": "cc50b40633a726171473f6ff7149a8252513e75045e6d2cce888bcc44f64759b",
    "research/pointer/observations/ethereum_reliance_samples_amendment3.jsonl.gz": "956cce0a8bba8b2f658a10a3c164b83b4cdc5f6257625ab142c97c2dee9f29bd",
    "research/pointer/observations/ethereum_reliance_summary.json": "107a616240c9770e295579b15195913789dba555af8b3704338d42e90e8f4c4c",
    "research/pointer/observations/ethereum_reliance_summary_amendment3.json": "184c5d96ed8cbcfcdd783e5d8e034bf7203fc8216e5a6de018f273a0009c204b",
    "research/pointer/observations/git.json": "3e3af4b25bfebe707f3333555e380424ebe5ddded96b933d4ba85196b626832d",
    "research/pointer/observations/sqlite.json": "0b8567b551026ae0bafc45b8e2fe9a9c80dcaea2b0d899dc68973889a7cd6cdf",
    "research/pointer/protocol.md": "e51ebc1152933a0d14d189c214626c53e5bac48368e2fb0138027fdf1fe06477",
    "research/pointer/replay.md": "fad324d75077eff9d684335f0cd78caa01a7970d266bbf79f92889f92be86e7d",
    "research/pointer/replay_git.py": "f5f8ad19d764326ac09ca1e06b9fe27c7e75d861ec0c0013b418681974be6761",
    "research/pointer/replay_observations.py": "ac5f9a93d4448e7fb11b72aed1326cda7092cd64bbea2b053b50d57e23fdd82d",
    "research/pointer/replay_sqlite.py": "3791377227bf36dfef34433ee0be59032b03f29936b255dcfefa971a50d5803f",
    "research/pointer/results-amendment-3.md": "d98219b69280d2a5e9b3f0a4f8c45f49474e8f45672994dcd8e8c08c1619958a",
    "research/pointer/results-ct.md": "2ad64764b047a6cca498ed322cd04cdd601f18918ad8472a7b176d466d41bdfa",
    "research/pointer/results.md": "cd4beb2782c6913fb4e76736e99608b6db3bb0abecee56e0f3d56599c7e6dc15",
}

OBSERVATION_ROWS = {
    "RELIANCE": "60b313ff775aa1f5d44f0a1f81df9a0642277d9b2a57bbdd95873f94cccae70a",
    "L-69b": "ec96f01ba581af068081f1ad834753d1333d0ad9389e6a476285d9062a399ccf",
    "L-71": "b499bb107a0f8d2bfe0e7928bc72b1b0e5dbb07c6b51d9a81ea03075149db642",
    "L-71c": "0b86362c9ea919bd3060f60feb61dc5cfada2e9115d5465809bf74809b08fe13",
    "X:thiele_machine_math_spec:spec:pointer-thesis": "5a2b8584a1d282034f79221dc72b89e59293731a8068f8de5ae1656357b18721",
    "X:thiele_machine_math_spec:spec:pointer-revised": "df37ba082e84e94d4e34d43d231b39674b66e8426e1db38e0ff95d338fa4f270",
}

SCOPE_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_scope_reviews.py": "450daf7ae5c96c49e57a32618dd1cf9ee53e274ffdcb1d2df7a3d9cca933ee70",
    "research/frame/scope_reviews.md": "ad035a3a584e830567324da86c7f29e02b2ba913b5519db6aedd76399c20e87c",
    "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
}

SCOPE_ROWS = {
    "L-17": (
        "e382fb7ebf9c9421c6d891d9466287f850df0ea0f771db8a699d2a396fbcc758",
        ()),
    "L-53": (
        "17d9d60217325c19fec8894b43cad00f0236681a7bbbbe27b6c94c1db23a669f",
        ("L-110c",)),
    "L-107": (
        "f631136324d3cca18bcee157aa1ce49b0f5a7d76a82c220f489687d464c6660a",
        ()),
    "L-108": (
        "fc106839f5f2547b9bf951fc9394943523e2505fde21d24e6a5bd39b95b1c31e",
        ()),
    "X:thiele_machine_math_spec:spec:second-law": (
        "a2802c39e847fa449e9dc12a4d9ffe845ae170dc028639240ef0495209e9061f",
        ()),
    "X:thiele_machine_math_spec:spec:measurement": (
        "7465c02e37ee3370f0b360b61af52417f69294824d7a3594c9750f1d9b732c84",
        ()),
    "L-29": (
        "28f0dc1d2c5d61f6fe74d5f9151e06d5adc5ac9070016634932c4e3b52817fd0",
        ("L-31", "X:thiele_machine_math_spec:spec:established-scope")),
    "X:thiele_machine_math_spec:def:established": (
        "693648e5a5d0101c956a539ba92c03e3c4bf8696f74c302d5f1acb9f1ef82902",
        ("L-31", "X:thiele_machine_math_spec:spec:established-scope")),
    "X:thiele_machine_math_spec:spec:entitlement": (
        "f5d946a396e3a77bb6b8a07c5d56db856cc1fb6acc5e6f711677bf7d4d99465e",
        ()),
    "L-63": (
        "8bf4d68bffed52104059c1f5efaa1823db8285f79cf906803a7e9d2b649344b5",
        ("L-62",)),
    "L-34": (
        "51d6188f462dbdf7743a9d2deeda8372008ce2ebd7f91ca0b1d891530a3edfb0",
        ("X:thiele_machine_math_spec:spec:orbits",)),
    "X:thiele_machine_math_spec:spec:structure-def": (
        "81c436dfdf7bfaf885a48ccfba0fe85bc5045e236125e5018919142ad160e3ab",
        ("X:thiele_machine_math_spec:spec:orbits",)),
    "L-114a": (
        "69c5e8a4cda486a36ded29483f81d73e8d34357150138922336207ff08ad7484",
        ("X:thiele_machine_math_spec:spec:continuum",)),
    "X:thiele_machine_math_spec:spec:box-over-base": (
        "e7a0f10952493928bdc0d34d1819a6db051ed4a0369cb5aa2f739d7c044a8243",
        ("X:thiele_machine_math_spec:spec:box-is-cup",)),
    "X:thiele_machine_math_spec:spec:edition-machine": (
        "265d6ed7bb54a69cdefe79ca1455b797c58e022ff1e54cf5316074d7f47de498",
        ("X:thiele_machine_math_spec:spec:fresh-editions",)),
    "X:thiele_machine_math_spec:spec:levers-def": (
        "e5ced749d93f172a0e57605bc1f69a3f75c0628b0fe1b50758690ff86fb46d60",
        ("X:thiele_machine_math_spec:spec:levers",)),
    "L-64": (
        "9e71e016b22e4709f305579f9cce19d32b88f8446447473bd9fcc5082c09a771",
        ()),
    "X:thiele_machine_math_spec:spec:fee-bond-budget": (
        "d37972837fdb60339943953cdc5e89d47dccea2ff1aa133913fca4f2418a821f",
        ()),
    "X:thiele_machine_math_spec:spec:casper-def": (
        "aad54bcadc395a7719de5f3578f7fc33b7cf55eff46bba1e0e4ad20f42883cbd",
        ("X:thiele_machine_math_spec:spec:casper", "X:thiele_machine_math_spec:spec:casper-examples")),
    "X:thiele_machine_math_spec:spec:slot": (
        "c8db411221146bd08a8483c15960326cde41f66e829f46d8abe90aa8512371b2",
        ("X:thiele_machine_math_spec:spec:gas-floor", "X:thiele_machine_math_spec:spec:gas-arith")),
    "L-T1": (
        "201dbf3c9b800eaa034e6e2c6a6fd3e30032f06b11624f4211d82e6fb453e0df",
        ("L-T2",)),
    "X:thiele_machine_math_spec:spec:strip": (
        "f7714d6a94c427e885a997f17e3ef91b17878223a8297a468cac45fdef2663a9",
        ("L-T2",)),
    "X:thiele_machine_math_spec:spec:pinned": (
        "de91d575d32302e29f10ac79189ad489e70be61594fcc006d6799a9f55251bfe",
        ("X:thiele_machine_math_spec:spec:pin-basic", "X:thiele_machine_math_spec:spec:pin-normal", "X:thiele_machine_math_spec:spec:wall-number")),
    "X:thiele_machine_math_spec:spec:recipe": (
        "015b72f3e182359fbc3a1680194161fec5fc52113235a6498ceddbea273ffe23",
        ("L-T14", "L-T18", "X:thiele_machine_math_spec:spec:lone", "X:room_time_erasure:spec:lone")),
    "X:room_time_erasure:spec:recipe": (
        "015b72f3e182359fbc3a1680194161fec5fc52113235a6498ceddbea273ffe23",
        ("L-T14", "L-T18", "X:thiele_machine_math_spec:spec:lone", "X:room_time_erasure:spec:lone")),
    "X:thiele_machine_math_spec:spec:tree-table": (
        "e75954cacfc86a9bff9d210924059803e8485c669d13c9be43d7714263f08594",
        ()),
    "L-110i": (
        "6e2e2b8df73952bc729500de5cd00fb3dd8c2217e69f2590c594daeb92255925",
        ("L-110f",)),
    "X:thiele_machine_math_spec:spec:kept": (
        "222560a1f74f5335b9ea16f202e2601b3fea2f7d493e0f176299e6eae235ed5f",
        ("L-110f",)),
    "X:thiele_machine_math_spec:spec:computes": (
        "e051877ca5eb9811b91278e3326309ee6e1c7085c160982128f226cb3d96a099",
        ("L-110f",)),
    "X:thiele_machine_math_spec:spec:computes-relation": (
        "d87d232d2b8251755c9b439e72dca5f1f87d5c4c64669c616f217320d64ca563",
        ()),
    "L-18": (
        "35816590eca83cc1e004bd958b4f12e0df4efaa09a3d774aaeab7b80b4357ec4",
        ()),
    "X:thiele_machine_math_spec:spec:pt-lost": (
        "d6a21bc4f564f5595409fd64b7688a39cb178446da5137c846778099d49a6281",
        ("L-P18",)),
    "L-88": (
        "cbcd14224fdc77ca24a7e3219e14aed958873bb72baf399b618ded85ec407432",
        ("L-91",)),
    "L-114c": (
        "fdd84a34eb2695066ae3dca4a45b609635f4a4ad6fadc748616c5d14ee332978",
        ("X:thiele_machine_math_spec:spec:final-answers", "X:thiele_machine_math_spec:spec:listing")),
    "X:thiele_machine_math_spec:spec:physical-ct": (
        "3e4c31480f8ff35fee69755a613651efaede065641d7b54b5641dea35934c768",
        ("X:thiele_machine_math_spec:spec:final-answers", "X:thiele_machine_math_spec:spec:listing")),
    "X:thiele_machine_math_spec:spec:device-identity": (
        "5f52fc0ccbce1ba40d1ff340abfe04e5b525f9f35b49d05ee562ed493917affd",
        ("L-79", "X:thiele_machine_math_spec:spec:some-input")),
}

EVENT_ROWS = {
    "X:thiele_machine_math_spec:spec:five-count": (
        "7d2d0299f7657064eafeb8d233c546a5bcb051d171292b6bf002e3483fd4fc31",
        ("X:thiele_machine_math_spec:spec:casper-def", "X:thiele_machine_math_spec:spec:slot", "X:thiele_machine_math_spec:spec:fee-bond-budget", "X:thiele_machine_math_spec:spec:quote", "X:thiele_machine_math_spec:spec:merkle", "X:thiele_machine_math_spec:spec:schedule")),
    "X:thiele_machine_math_spec:spec:copy-not-system": (
        "11fdf65b0668bd74120e81e59e3c330a79b2438d87d7c1e9f8ee63a6c80d8431",
        ("X:thiele_machine_math_spec:spec:five-count",)),
    "L-65": (
        "f8ad52d4265384c25b4d2ccd9a3bc8fe81e3f5b3d6ce4a821471fd4eee5d1958",
        ("X:thiele_machine_math_spec:spec:five-count", "X:thiele_machine_math_spec:spec:copy-not-system")),
}

SPEC_MEMORY = "X:thiele_machine_math_spec:spec:dephasing"
SPEC_SERVICE = "X:thiele_machine_math_spec:spec:dephasing-rate"
PRINTED_MEMORY = {
    **WRITTEN,
    "monograph/checks/ch21_dephasing_after_the_tick.v": "7eea09caea2e93e09633c4bd4e0ccdf0b19b83a13550d60a79733918d21d816e",
    "tests/test_memory_spec.py": "51238e31480c459e4a9f07ed0dea03123e776c492128b10876d19311f5a207c1",
    "research/frame/check_memory.py": "62ada1af5ec9988cdeb158afd5b59ea7c99a4c540de02cfc8f27336e64989af5",
    "tests/test_enlargement.py": "bb39ff663ee8b6b915e91a9030e90acbea9a92deef38fe248e35eadc05337144",
    "tests/test_appointment.py": "08ff00b2ae2f1563fedfb6c790f29fad3445738b6c3fd315917c37589f036dca",
    "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
}

COMPLETION_EVIDENCE = {
    "research/frame/Precision.lean": "1a8a0cc59e51213dd8a9a9196bf40f6247c0c650438abf551fadd999b09e8322",
    "research/frame/printed-precision.md": "4ce1ccc25b145138185f121891ae47e317de9d43b03903c854b1b7d9b2a4d237",
    "tests/test_printed_precision.py": "0e1202c4eb43338e5708a1c3ee05168ba60474a1ae0c12711d660a7967312af6",
    **WRITTEN,
    "research/frame/check_completion_pass.py": "806d095761e3231ab6bcc8db6e4f9ed592c1cb7885ddf719d8826138b2556c95",
    "research/frame/completion_pass.md": "57731b095a7aaddc78cbc09fd958675e75aa28cff5cd88b2b7b663baa07eef95",
    "tests/test_completion_pass.py": "cdf0f774ac29dc060d85bd52679da3b4db7e1d04afd3f06640abd7ba8d80e7ce",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/frame/HeatTransfer.v": "c68955b696aded12d9ebe244451f337336a8199e72cf0355397c55dcfdbefe21",
    "monograph/checks/ch20_heat.py": "c7e2a298d0f044dd9601471668531df110ee49d161a6edd27761f636b804f4f8",
    "monograph/checks/ch20_walker.v": "9b2e8fe3f1f37f22f347f2c648275cc6d78028305401718b1c2b601449fa01c3",
    "monograph/checks/ch20_newton.v": "21d47ecb5cd8b32fb9742df6ee4c3350c61b63cbaeae3a4c81e1216ffcf35edc",
    "monograph/checks/ch22_rounding.v": "22915cee069892e3b21972a3e1c2bc06dc20c37a84317b1d861b2bd7dca48813",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
    "research/frame/turing_source.md": "567b112bff52e62b2ec1ddd93b5ffa918e0c761c0df558965652b377b4c147a9",
    "research/frame/check_turing_source.py": "1d273c06a815ff58d3d1dbc635aef524a879ac23932aaa07637f805b56ac0313",
}
COMPLETION_SCOPES = {
    "L-73": (
        "6fbf53e4d3d86371d79885d4d40927bde2086603a802dc344a01ca9a4525f504",
        ("L-73b",
         "L-73c",
         "L-73d",
         "X:thiele_machine_math_spec:spec:thermal-floor",
         "X:thiele_machine_math_spec:spec:raise-heat",)),
    "L-73e": (
        "249fe65414afdf6148c311ef8e7aeeedc9bdccbbea344102053b76845ed4f325",
        ("L-73",
         "L-73c",)),
    "L-73f": (
        "a426d2c167fbd18e503c83608c78d37956e82e68db8beff14292ae12e6da79a8",
        ("L-73",
         "L-73b",
         "X:thiele_machine_math_spec:spec:known-state",)),
    "L-78": (
        "d2e66902cf988637e83b384c3af5b2e9a69d019ea89d0c24c98760fbbbb8de26",
        ("L-73e",
         "L-73f",)),
    "L-82": (
        "6ab8454b150ca5ec5f6066de204d20cd653b9c8e8709dd1cb007af131dc91b05",
        ("L-P19",
         "L-83",)),
    "L-84": (
        "468fdb2384459c0c14c1d7601950e9e4b1e3b35fe2eda9b958b9f1ece10c9750",
        ("L-82",
         "L-84b",)),
    "L-T11": (
        "e8cbed97f8db45d78454c9b800764a89c6a9c533067b1d74c31300a9e76ae068",
        ("L-73b",
         "L-73d",
         "X:thiele_machine_math_spec:spec:known-state",
         "L-T16",)),
    "X:thiele_machine_math_spec:spec:landauer": (
        "f1beb694c228cbac1177ada5a70ddf52331ca2a57f2df852d3e089804499605a",
        ("L-73",
         "L-73d",
         "X:thiele_machine_math_spec:spec:thermal-floor",)),
    "X:thiele_machine_math_spec:spec:floor-conditions": (
        "023632296dd1104adbdf31127c0e43e6556e549caad3c2705273d30cb0eea1be",
        ("L-73c",
         "L-73d",
         "X:thiele_machine_math_spec:spec:thermal-floor",)),
    "X:thiele_machine_math_spec:spec:ldb": (
        "c1182f219b05dde80e0d70d6d771025350b3b2330e85004a5eb7d41c6ea50e3b",
        ("L-81",
         "X:thiele_machine_math_spec:spec:walker",)),
    "X:thiele_machine_math_spec:spec:rounding-reading": (
        "0deb95519513b2c11be458842fc79f1438fa780a65fab70d11b29c6025b81e3d",
        ("L-T23",
         "X:thiele_machine_math_spec:spec:rounding",)),
    "X:thiele_machine_math_spec:spec:energy": (
        "6b0917cc1cd78db7458f369b7b50eb48bac5e59eabe8b188736985555886875e",
        ("L-T11",
         "X:thiele_machine_math_spec:spec:wall",
         "X:thiele_machine_math_spec:spec:pacewall",
         "X:thiele_machine_math_spec:spec:prices",
         "X:thiele_machine_math_spec:spec:wide",)),
    "X:thiele_machine_math_spec:remark-after-spec:turing": (
        "31452b659eb60b8ee391e4cdb01e5f7bfa8d30d4cca5673e454bf84a8fb7834a",
        ("L-109b",
         "X:thiele_machine_math_spec:spec:turing",
         "X:thiele_machine_math_spec:spec:physical-ct",
         "X:thiele_machine_math_spec:spec:listing",
         "X:thiele_machine_math_spec:spec:final-answers",)),
}

LAYER_AUDIT_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_strip_layers.py": "4aec31521ed0ad49d1e0c832200ae1421dff998db397f574641a43f637add3a5",
    "research/frame/completion_pass.md": "57731b095a7aaddc78cbc09fd958675e75aa28cff5cd88b2b7b663baa07eef95",
    "tests/test_completion_pass.py": "cdf0f774ac29dc060d85bd52679da3b4db7e1d04afd3f06640abd7ba8d80e7ce",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "monograph/checks/ch22_mixexact.v": "744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151",
    "monograph/checks/ch22_xor_search.cpp": "d6dd0d038455d715dbe76db4f09452cd508d64b319f867e4bed1325f0ca437a5",
    "monograph/checks/ch22_toll.py": "f96685ab77e772ddda06990bc44acfe09ba8a845bb06dd55e3a3f1206dd17796",
    "research/frame/strip_layers.cpp": "8e21d4216a800ecf4bbf55d9aedeae534ff8a531991c2dea6e1b2bcd41ef7a5b",
}
LAYER_AUDIT_SCOPES = {
    "X:thiele_machine_math_spec:spec:wall-prior": (
        "321225c7c8b68913e3605c04956406c22b48e3fd4368c84e897a770e71459b80",
        ("X:thiele_machine_math_spec:spec:wall",
         "X:thiele_machine_math_spec:spec:pin-grow",
         "X:thiele_machine_math_spec:spec:pin-free",
         "X:thiele_machine_math_spec:spec:pin-merge",
         "X:thiele_machine_math_spec:spec:pin-normal",
         "L-T13",)),
    "X:thiele_machine_math_spec:spec:staircase": (
        "33071f5b7353611405c4b3129bc54ce0375a9e1290c204ace637d197ca218e98",
        ("X:thiele_machine_math_spec:spec:wall-prior",
         "X:thiele_machine_math_spec:spec:pacewall",
         "X:thiele_machine_math_spec:spec:cut",
         "X:thiele_machine_math_spec:spec:lone",
         "X:thiele_machine_math_spec:spec:timelaw",
         "X:thiele_machine_math_spec:spec:prices",)),
    "X:thiele_machine_math_spec:spec:mixing-scope": (
        "6a6931f35bf9548749fc333256e2a38c8d6085967121a184f4e3c78672bd94f2",
        ("X:thiele_machine_math_spec:spec:wall",
         "X:thiele_machine_math_spec:spec:mixing",
         "X:thiele_machine_math_spec:spec:mixing-play",
         "X:thiele_machine_math_spec:spec:mixing-wall",
         "X:thiele_machine_math_spec:spec:mixing-ceiling",
         "X:thiele_machine_math_spec:spec:mixing-exact",
         "L-T33",)),
}

BRANCH_AUDIT_EVIDENCE = {
    **WRITTEN,
    "research/uncomputation/check_branch_review.py": "09030c8a7dcdc3dc704b1e686f512f9c800a9274e2fea04ba3ef091d7e96bee2",
    "research/frame/completion_pass.md": "57731b095a7aaddc78cbc09fd958675e75aa28cff5cd88b2b7b663baa07eef95",
    "tests/test_completion_pass.py": "cdf0f774ac29dc060d85bd52679da3b4db7e1d04afd3f06640abd7ba8d80e7ce",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/uncomputation/branching-results.md": "5359107f5d287046e8ba779dfce557dd62602d23652198edac14323ddb0cd20f",
    "research/uncomputation/branch_boards.py": "0c040638fb86045eb2c1b3e0c5643d1cd4326310a4a1f7f021281edb485a26d6",
    "research/uncomputation/tree_mixture_path.py": "4a6e531568df398d7689da4c33e225c2a5af4277cb8e8a1318b7e0dfa3e914b5",
    "research/uncomputation/tree_penny_path.cpp": "9e4df91614846e2bec0d40bd8f3468ed28dc1f0a66f1b11cf3dec81be3931c8b",
    "research/uncomputation/tree_clock_tools/checked/AnySwap.v": "e1cea9b8d8a4249d2cb415c5d000f9a514af8eaecb0b88e13970f1cc76ab8a8d",
    "research/uncomputation/tree_clock_tools/checked/check_swaps.py": "ac9743c661afb0a6adc113dffb0dd21b60243bc78b7103fa11b0c7de9cbf9d4b",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
}
BRANCH_AUDIT_SCOPES = {
    "BRANCH": (
        "a3d241f33b18d43d76d377c411127ec256863066386b62a70b776ad05c804659",
        ("COMPILER",
         "TREE-CARDS",)),
}

PACE_AUDIT_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_tree_pace.py": "680dc1e9afb76a0abd5b3ddf3ec3e41f3c1e0ede812f2808cf3dd2cec4ed8718",
    "research/frame/completion_pass.md": "57731b095a7aaddc78cbc09fd958675e75aa28cff5cd88b2b7b663baa07eef95",
    "tests/test_completion_pass.py": "cdf0f774ac29dc060d85bd52679da3b4db7e1d04afd3f06640abd7ba8d80e7ce",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/tree_pace.tex": "2dd38398af641da1854cf84c7df149c5cbde7060b29f3073ea99cb5783f08f37",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
}
PACE_AUDIT_SCOPES = {
    "X:thiele_machine_math_spec:spec:tree-pace-reading": (
        "8f397cac583628039e2bb7e2af7fb7336bd680214465dff6212d3fdea92c919d",
        ("L-T27",
         "X:thiele_machine_math_spec:spec:tree-pace",
         "X:thiele_machine_math_spec:spec:pacewall",)),
}

VISIT_ROOM_EVIDENCE = {
    **WRITTEN,
    "research/frame/check_visit_room.py": "fce0355be1092e8b733babcae33f95a401f9c4fc53040f96bd5536a5f9442411",
    "research/frame/completion_pass.md": "57731b095a7aaddc78cbc09fd958675e75aa28cff5cd88b2b7b663baa07eef95",
    "tests/test_completion_pass.py": "cdf0f774ac29dc060d85bd52679da3b4db7e1d04afd3f06640abd7ba8d80e7ce",
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
    "research/frame/VisitRoom.v": "ba54f452cf5c194ff32aa953f67ced8bcfea0fe33282e717783825f1f9df01c0",
    "research/uncomputation/tree_clock.cpp": "589e8f93eb43bd230470637c045286c0fd25a5eecbbb1e1c917657a0dfe31d31",
}
VISIT_ROOM_SCOPES = {
    "L-T21": (
        "f8ed055ea864898abc6f05cb80d543af22f89a3f0af91b13356ab47ebcd264da",
        ("L-T20",
         "L-T22",)),
}


PLAN_INPUTS = {
    **WRITTEN,
    CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
    "monograph/tree_plan.tex": "e109b8307c5f9178cd747f22cdc1bdc288101cb3d90f5601b00cfdbcf05a01f5",
    "monograph/tree_prune.tex": "9875c4835651590aac9b338544b1a43272803ebb45e93c86f6bef3f70bfc1f0b",
    "tests/test_threshold_reports.py": "dd128ac84e99ae3361e90aae830f611ac2a54fd420db05f56b1f2e228ac0b43f",
    "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
    "research/uncomputation/tree_clock_tools/checked/Hills.v": "bced1b2b11d1f16f38127eb8958f1221f2888472c22a166d71801ae74bb7aaf4",
    "research/uncomputation/tree_clock_tools/checked/Match.v": "c594fca73e490f0ae5129639b192b8b26db99ec683c148564ae77d0e2d753f05",
    "research/uncomputation/tree_clock_tools/checked/Finish.v": "0c76c5e99a0041a3d70297250cc8d8e5d9590848d1411e5d9c64bfaa780ba2b9",
    "research/uncomputation/tree_clock_tools/checked/Prune.v": "1309c532697160919f7d7cbe15ce6b31b8a4efd8860919dad5eadfa119f41ac5",
    "research/uncomputation/tree_clock_tools/checked/Corners.v": "0ebd91ee07660722c6a2d176e3467b9f244e478759ce1d853c1e9736f171fdef",
    "research/uncomputation/tree_clock_tools/checked/Packed.v": "bb5e520e827f3c936e0cc2e8aa8fa60eb463ad7e940cf1050e35fa52f513dd31",
    "research/uncomputation/tree_clock_tools/checked/Plan.v": "59a3461cbecdd80567cbf5e6d008b14157a95371df40db6ae59a011011ee58d3",
    "research/uncomputation/tree_clock_tools/checked/Totals.v": "7f6ff12f54b3659e91139237fbb4f81a77081ecaf310eb78ebfdc165af4d5061",
    "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
    "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
    "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
    "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
    "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
    "research/uncomputation/tree_clock_tools/checked/Early.v": "6751d702c4909984df792f6edcd082259430162ceba85723a5b4159a6d52e6b3",
    "research/uncomputation/tree_clock_tools/checked/Fill.v": "a10f2d4dbb509673254bdfd422e15b3ac7c9917136f363e5b0c95d8620709fc6",
    "research/uncomputation/tree_clock_tools/checked/CleanFill.v": "38ae33b29f15fb9f0cef74082056a82b7284ed782978eb9e66e4e13d9a1ab03a",
    "research/uncomputation/tree_clock_tools/checked/Assign.v": "924ef844de2a22b1a0b78ac3367cf153d8a00180e91f3bd14d88826e31fd5548",
    "research/uncomputation/tree_clock_tools/checked/Pending.v": "44f12b91e895ff6f3d67def0766a9032a07c7c5c44397987260b125a20106d08",
    "research/uncomputation/tree_clock_tools/checked/Extract.v": "334797a931112e420fdd41e769c48f7982b583968718f7b3830a70ab6aa83b91",
    "research/uncomputation/tree_clock_tools/checked/Converse.v": "8cb4cf6b3f0e32d7b4013fb4b8066a0fb7a99d9d967f12f21765a49a2b653470",
    "research/uncomputation/tree_clock_tools/checked/Least.v": "fb3c63ee783502f6b5de82b828f69cb7011ae866b9a3dbab694b78a71033ef7d",
    "research/uncomputation/tree_clock_tools/checked/Speed.v": "31e0ae8442165f532e39f6d24f6adec10540005d5fb77c14c935770e8286ee47",
    "research/uncomputation/tree_clock_tools/checked/check_corners.py": "e97894c6efb51e53e3b5c5062db1d9cd72479a364f6160816fe205e32856f153",
}


TREE_SPACE = "X:thiele_machine_math_spec:spec:wide-room"
TREE_TIME = "X:thiele_machine_math_spec:spec:tree-poly"
STOCK_REPLAY = "research/frame/check_tree_stocks.py"
STOCK_EVIDENCE = {
    **WRITTEN,
    "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
    "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
    "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
    "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
    "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
    "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
    "research/uncomputation/tree_clock_tools/checked/Watch.v": "341f3dd305bcbf530f49d15062020c755851252076b06ea51dd755400443abf3",
    "research/uncomputation/tree_clock_tools/checked/Exchange.v": "b94245b180748ea749657b8dc64491732215c23d99187602cd2469f876e4a378",
    "research/uncomputation/tree_clock_tools/checked/ParentVisit.v": "c45d1b9b7b572b348e86e9e700bbe39ed492c627eedc7a83fd9c2370324d07db",
    "monograph/checks/ch22_tree_walk.v": "a08d36aad81046af0aca35dbbf0d80ea423d37f6024d1a71bd9c31003ad71926",
    "research/uncomputation/tree_clock_tools/checked/TimedVisit.v": "fa4f19af2576ddc3628f9fac38165c05276da4b26ce0127dc5c650fed121b77f",
    "research/frame/TreeStocks.v": "b3fb13361e1926872c0f2c6f5a74cfc56277f45cf8bab5bd4156d50a37121772",
    "research/frame/EarlierTree.v": "6710a0f80519e88e3e80b1a24ea0864fd10ec733cd6fda56f139728088358fd5",
    "research/frame/TreeTimes.v": "0fb10eac7ee5aa72e5d7b5c924dde10fd7575fd518bb065919be75b0297ac8e5",
    "research/frame/check_tree_stocks.py": "a44eb7eaac6d664029a855201db6dc893d98ffb27c8d0b31d69bf26e3d4437e9",
    "research/frame/check_tree_comparison.py": "076f9cdeb4f3ad34ce011f26a2a69663955bee0e9ddc4e7fc50d1e7ec7dbb2d0",
    "research/frame/tree_stocks.md": "5d8c3033861c4bec47ebc467e80872f6b9fff32b7db9e671c45e4986f9f54f7b",
}

HARDNESS_REVIEW = "research/papers/reviews/pebbling_hardness"
SPEC_HARD = "X:thiele_machine_math_spec:spec:hard"


def replay_hardness(key: str, root: Path) -> str:
    # The passage record covers both statements. The Lean replay covers the step to a visit.
    subprocess.run([sys.executable, f"{HARDNESS_REVIEW}/verify.py"], cwd=root, check=True)
    room_cases(root, "tests/test_pebbling_hardness_review.py")
    subprocess.run([sys.executable, "-m", "research.frame.check_visit_reduction"], cwd=root, check=True)
    return key


COLLAPSE_REVIEW = "research/papers/reviews/collapse_models"


def replay_collapse(key: str, root: Path) -> str:
    # The validator prints a key only when every clause of that statement matches its reading.
    result = subprocess.run([sys.executable, f"{COLLAPSE_REVIEW}/verify.py"], cwd=root, check=True,
                            text=True, stdout=subprocess.PIPE)
    if key not in result.stdout.splitlines():
        raise ValueError(f"{key}: missing from the collapse-model review")
    room_cases(root, "tests/test_collapse_models_review.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch21_keeping.py]")
    return key


RESET_REVIEW = "research/papers/reviews/reset_experiments"


MACHINE_REVIEW = "research/papers/reviews/machine_models"


def replay_machine_models(root: Path) -> str:
    # The validator exits with an error while any clause of the printed row lacks a passage that was read.
    subprocess.run([sys.executable, f"{MACHINE_REVIEW}/verify.py"], cwd=root, check=True)
    room_cases(root, "tests/test_machine_models_review.py")
    return "L-3a"


SPEC_FOLLOWS = "X:thiele_machine_math_spec:spec:thesis-consequences"


def replay_thesis_consequences(root: Path) -> str:
    # The collapse-model review must still match every clause of the remark, including the cited sentence.
    result = subprocess.run([sys.executable, f"{COLLAPSE_REVIEW}/verify.py"], cwd=root, check=True,
                            text=True, stdout=subprocess.PIPE)
    if SPEC_FOLLOWS not in result.stdout.splitlines():
        raise ValueError(f"{SPEC_FOLLOWS}: missing from the collapse-model review")
    # The script compiles both proof files from source and compares each theorem's assumptions.
    result = subprocess.run([sys.executable, "research/frame/check_thesis_consequences.py"], cwd=root,
                            check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines()[-1:] != [SPEC_FOLLOWS]:
        raise ValueError(f"{SPEC_FOLLOWS}: the proof replay did not finish")
    room_cases(root, "tests/test_thesis_consequences.py")
    return SPEC_FOLLOWS


WIPE_REVIEW = "research/papers/reviews/row_116b"


def replay_wipe_sources(root: Path) -> str:
    # The validator exits with an error while any clause or book sentence lacks a passage that was read.
    subprocess.run([sys.executable, f"{WIPE_REVIEW}/verify.py"], cwd=root, check=True)
    room_cases(root, "tests/test_row_116b_review.py")
    return "L-116b"


def replay_reset_reports(root: Path) -> str:
    # The validator exits with an error while any row or book sentence lacks support in the reports read.
    subprocess.run([sys.executable, f"{RESET_REVIEW}/verify.py"], cwd=root, check=True)
    room_cases(root, "tests/test_reset_experiments_review.py",
               "tests/test_book_checks.py::test_python_check_finds_no_failure[ch20_heat.py]")
    return "L-73g"


HEAT_EVIDENCE = {
    **WRITTEN,
    "research/papers/check_heat.py": "c9abf34ba1be757194800fc125b62e11279b305a175154dda36bee8421892996",
    "research/papers/heat-audit.md": "949d613dd9f27f8b407c34a11b5ef45c5f5fbbaa033c18e3d68a34373f8c46cf",
    "research/papers/heat-sources.md": "cbefdcaef4607e09df097df2ba390c487f68b0f4cd828618cd47af37a0ee4577",
    "scripts/bead_erasure_sim.py": "e2fa35101393c45bedece3f326a6201521f3fa0fd2a916b36269b500283e892b",
    "tests/test_heat_audit.py": "752ccbb9e129da3ec54a1b57ab2378ffa58b7247dca92d953aeec2fcb8cdd2a8",
    "tests/test_bead_erasure_sim.py": "c782654660f0c4d98ebe086a1cee5a052d1c62796a4db944329ad61b56fa1b87",
    "monograph/checks/ch20_heat_floor_proof.v": "ca879b06844e7dd93b2dcb798cc043fd42a965b99fb6a47b00457e851902c965",
    "monograph/checks/ch20_driver_and_exact_reset.v": "e6300966d785a5bbe1aa8ff0b6b62f662ccc9740d0ce208775f5cf9ada851a9c",
    "monograph/checks/ch20_near_reset.v": "5c92890d0d399842726479b2132f01f4e1ac380d8cf8d3c60ff8d1186a5f5ba0",
    "monograph/checks/ch20_uniform_piles.v": "ce258684df30c98fe7e600437be6aeb66d0eaa0bd7a643dca26b8987ddbf136a",
    "research/frame/HeatTransfer.v": "c68955b696aded12d9ebe244451f337336a8199e72cf0355397c55dcfdbefe21",
    "research/frame/HeatChecks.v": "cf2225e19cdad6ad3fe3db6c7fcc4e7938308719e8e4c69b35eaaaabb513f6f3",
    "coq/kernel/nfi/PermanentCertificationEntropy.v": "c0151d9f52b82f949aeb53b246c54a1a0f5fd62feb9ce3f28dd6e57ff61b29dd",
    "coq/kernel/nfi/PricingOnePremise.v": "8aafa6f445cdb367ede518bb426d5c00df94f1c2a18b55fdcd1a32f3e9a19249",
    "coq/kernel/foundation/NecFEntropyTight.v": "7158bcf3d66fc975cd5da79490b80772879fa87d3a69fdbca46614596c949db6",
    "monograph/checks/lean/ThieleBook/DomeMotion.lean": "1e7194bf60fd98b0cb4b3b45c979feaa469d7bf87531dc25dd6be99ba7d2e0e8",
    "monograph/checks/lean/ThieleBook/DomeFlow.lean": "336cd7a2db63c6f676aae56f3758ee767304ea487a61f290b79c94d276f5919d",
}


def replay_heat(root: Path, batch=None) -> str:
    """Rerun the printed bead simulation and every batch the heat rows rest on."""
    if batch is None:
        batch = {}
    done = subprocess.run([sys.executable, "research/papers/check_heat.py"], cwd=root, check=True,
                          text=True, stdout=subprocess.PIPE)
    if "HEAT" not in done.stdout.splitlines():
        raise ValueError("HEAT: check_heat.py did not finish")
    room_cases(root, "tests/test_heat_audit.py", "tests/test_bead_erasure_sim.py")
    for key in ("L-73b", "L-73c", "L-73d", "L-74", "L-75", "L-76"):
        BatchReplay("research/frame/check_thermal.py", key)(root, batch)
    BatchReplay("research/frame/check_dials.py", "L-84b")(root, batch)
    replay_reset_reports(root)
    return "HEAT"


SOURCES_EVIDENCE = {
    "research/papers/source-check.md": "cd0eeb5c7cf2bef9d4c53047f6f3fecd19a0e50a04ab89cec896ce34fcf96c0d",
    "research/papers/sources/README.md": "12b8d4e1d013cc194a7d03905fe4ed63423cd59fc50ab7d7fd6923ec3a4b20b0",
    "research/papers/sources/verify.py": "d6186a334d23d66090df2214773eb2eff853f58a4fa35ab87926ea54dd346763",
    "research/papers/sources/records.json": "94b2037f260507c9120edc1e0e03969cd06bfdeb38b6882aca39cb0406e04ca4",
    "research/papers/sources/mentions.json": "0390029bda60a1b86cf2d082a88255d4a1ddf6e3f5f69c736ace160df461b777",
    "tests/test_sources.py": "e0d6291273878476f5ffc4b31d805f424ebf6a59c8336d89255aa0fb33e1dc44",
}


COVERAGE_EVIDENCE = {
    "docs/ASSURANCE.md": "b603d9f5fb44bc14de289e4d09a48ed2f9543b1a45798da5cd2eff114bc3223f",
    "scripts/coverage.py": "3faee46cfcd30956b23f20ad0cd615e27fb5c8a155145f19957c109f17c506db",
    "research/frame/check_coverage.py": "4a80463cc4b53eaef61159a829f86ff282aae7cb447aeb06cd59536932b0c5bc",
    "research/frame/coverage_figures.py": "40bea53f33dede7ac077c7a7448398b37785f264808e5b9215ebb83c4fd75aa5",
    "research/frame/DrawerHalting.v": "da08c4d79024a793fc46b2976aa5d6eafbbb8bfd4287ffcff7effd62dc643937",
    "tests/test_coverage.py": "e1b71eca2ad19f4f575638b84c896c0fee55a668918b83ea58d47951afad1ce4",
    "tests/test_clock_comparison.py": "2b6872d6a56062719db3663a6e44b8f4d1996a5918e9c0b4b8bcc4ee26e9da0b",
    "research/frame/comparison.md": "311c44f9401cf5bcb377be5ea85a4b644f8dcd8ef7f376699d11c388861e502e",
    "research/frame/growth/check.py": "2466f225c68946f47033621942fd2ec22338735241129dc784480c33c2cccc40",
    "research/frame/growth/poles.py": "0094fe30f848c3e157eee48338caf83e2018077901e2779981a33b98e2401b3c",
    "research/frame/growth/poles.md": "37fd6fe0e08d58d294de42d87f6d4554108c62e2504d631dde19b4148f437066",
    "scripts/proof_links.py": "d733ce03b1714278bde43ef932f38cf876eb9515753c2407715ddbd7ec5a5982",
    "research/uncomputation/tree_clock.cpp": "589e8f93eb43bd230470637c045286c0fd25a5eecbbb1e1c917657a0dfe31d31",
}

# Every coverage record, so a changed mapping is reviewed again.
COVERAGE_RECORDS = {
    "docs/coverage/0.tsv": "fde0e463297a481d12e2ba73da900fd65df4b84b54ea89ba4ee20c11a17dc5cd",
    "docs/coverage/1.tsv": "7eb9e988913e83a2d236dd0a9dc9dbfbdb25fd7929603ab59c7cd83684928791",
    "docs/coverage/10.tsv": "a31f3170ba457375e045f72f8436ac34be259bd9059bf6bea978d187d2f88e39",
    "docs/coverage/11.tsv": "a39bec475e986ff5d2735b0087071d219a99f76603686d845dbb5ed23752130a",
    "docs/coverage/12.tsv": "8b060d15e20c84cf79b5de51293137eebe966a02b3db65950656b4e4583bf115",
    "docs/coverage/13.tsv": "6ab18b10c0417dd4d6c8e47d817c8cb74e48dc87e0740e5ce5e6147ede1f24bb",
    "docs/coverage/14.tsv": "1b6fa5510ce7fb491812fd336336ba26c024e26cd4f0bd7ef2dd47a7dd97f6fc",
    "docs/coverage/15.tsv": "49f1813da290209666e24c7c16c7e637cfcb86fa89a0cde01ec4fe6530328d0a",
    "docs/coverage/16.tsv": "32705872ea593655f10b3b80765a58c5c0b929eafe40c5bee18b76c904fd33a8",
    "docs/coverage/17.tsv": "893ee904075f323c86f900cfea36438b3bd71cb8769eb19d766ed86aea523849",
    "docs/coverage/18.tsv": "4e3db5ae1364fd001b3ef9cd4a447f00342b4239eb1e0b435fcee7e2fd611097",
    "docs/coverage/19.tsv": "d80569b00e5c2dd3b98e3e6f2bddb4c5be585a60e875b37ba5c1ebaa698821ac",
    "docs/coverage/2.tsv": "e2e6f9fe0529100b974355c78e444ba8ea25a7d6c8e391975757a1a4bcb29b1a",
    "docs/coverage/20.tsv": "3715ff7aad6565cf806015569e348700e3af3e0e50be2e0928ae87eef4bbce24",
    "docs/coverage/21.tsv": "4c01a4e53c09c93b1c502311abc23ea9b6d0168b6981c09c99edf0e6899a683c",
    "docs/coverage/22.tsv": "42acd26d81b8d04a23ffb7fd6ad9f7615d9a6f1d0c08d16715d305f6dc9e0f33",
    "docs/coverage/23.tsv": "4f44b6e064b8d9444073460c9c4334180fddc4b3a51486b28fb6f84e66a8282d",
    "docs/coverage/3.tsv": "a74f2e96d3e1277e9d93b241c049c535d9808e793bbae7798310fea1e05a1f28",
    "docs/coverage/4.tsv": "5a78f555ab4c3477988b0746f350fb762bed599a470b6496efcd6a89d80c525c",
    "docs/coverage/5.tsv": "577a8c8b38856f15cae7e28c4091c767fabc8e6d7fe2fe3de2286ee57e96c4c1",
    "docs/coverage/6.tsv": "20da2d8f9aef1c5eb4a75fe75937361a7799efa31236f327755a2e91e6ac400f",
    "docs/coverage/7.tsv": "17346832bcd34d954c1fb6b899ca892ab44f911715a0263881e140c2926ad2e5",
    "docs/coverage/8.tsv": "9842baf63a505ad464ac59ced3ec4e1df324f03900690fc056f72775d642ec0d",
    "docs/coverage/9.tsv": "0c0c751b3714aafbb7ee2c68509e0c306a450df76d63925b06763841549e202a",
    "docs/coverage/A.tsv": "6afa37b6d7fa56d34717fc47ff59b79b948e6f3cdbf8d7958bf551d249bcd7b9",
    "docs/coverage/B.tsv": "5f2849590ae00aadc97882629bcf4a082faf981221d23e25eea8c11453221e57",
    "docs/coverage/C.tsv": "12ff6b48c90be884d7e871483720340e21e83c50087930d420ab8c2fe9cef3ff",
    "docs/coverage/D.tsv": "c30c1299e1d1715b9aec930d24417882ff89c92dcca9cb898cdaa2b643b01c8a",
    "docs/coverage/E.tsv": "8bd610b648c97b3926f80ca13d126971b17a99fdbffb72906e8af79345cb880b",
    "docs/coverage/F.tsv": "c078f1f1b71d2b5a27ba8462cb05d7f39307c8c3a87e19b5c7fd77716eee87ee",
    "docs/coverage/G.tsv": "e28477bdf2edb4886ca42d7de84377ecc453bc98dc350bf5a25d4e11ee8793df",
    "docs/coverage/H.tsv": "11fdc21f32a7988fa86ce642e091d464d0a67213bd513c2af281c6ddc020f582",
    "docs/coverage/W-front.tsv": "af565f4f0a06df81fc705c0bfcb6bac0939e644bb166e657a888b40271d1ce2d",
    "docs/coverage/W-sources.tsv": "a9f54548f889a5106fd503924ee02c63e0b5f752ca10be3b2b9fef8df2ac9c2c",
    "docs/coverage/W1.tsv": "f72dbb7bc59e6e4d9f4b6eb71f5347b076f2f485f30e711940882a92c283ad88",
    "docs/coverage/W2.tsv": "8d1a8aefdcfbf1dc06b38f1556a778277ad92b3dfbf9d0b719b84ad2d80e3763",
    "docs/coverage/front.tsv": "9304ab139b3e108d52fa3bb35df3b06e27a46a5ab1e43ce63b54403153751532",
    "docs/coverage/sources.tsv": "27d6646e93f801e3ca43eb95c02ef1431216988ff48ff594c2abbc5c3ceff5af",
    "docs/coverage/notes/research/papers/sources/README.md.tsv": "bebbb60fea2e98717b40cb545540fc71f38cfdde48fcaeecce4a4ad688b63568",
    "docs/coverage/notes/research/borrowed_room/README.md.tsv": "348a487a1e35fc1a1a0b1c989f2a2b7a7ba140f6fa7875cea027eac190592bbb",
    "docs/coverage/notes/research/borrowed_room/and-tree.md.tsv": "87b1e794ed5bee381a973c500292f24b9673f029d4c45ccd3d8b77115eac2d4b",
    "docs/coverage/notes/research/frame/advance/README.md.tsv": "2b51bf76070603646053df058667c3ae2b0eebccd2b0e47f82ec58d6651b7b61",
    "docs/coverage/notes/research/frame/backwards_read.md.tsv": "12e31c5667721c7b14c80f1accf5e7329c0f98a5297d8108ed187ddb85c9ca71",
    "docs/coverage/notes/research/frame/base_and_models.md.tsv": "12d172a741f5d29a3c835d9b8c734bb217a88cd62d1e295ce9384a815ff58243",
    "docs/coverage/notes/research/frame/bins.md.tsv": "2381cdeffb72032e71b6b8021b1cfef89dfeec754a6e825a549030bf9d35eea0",
    "docs/coverage/notes/research/frame/button_room.md.tsv": "4bcf409ee630eaa7ccea7185e44d69953fb162870e0f21224ea36af50815847c",
    "docs/coverage/notes/research/frame/card_to_pair.md.tsv": "0903605a55208099225daca638e885ccee6756ff44941ff2407abdc54f0f78e3",
    "docs/coverage/notes/research/frame/closed_world.md.tsv": "56632f5db55c8d272dc2c3330f915d6a936326166587a6fb61436acd872f80f3",
    "docs/coverage/notes/research/frame/collective_rate.md.tsv": "6b6cb81a6c6c8c2efdab18a9a1caa3c7c2d86da1eaddcf987042cb9ac0e42a66",
    "docs/coverage/notes/research/frame/comparison.md.tsv": "3a65bcb2d6e6446863a6835ed158865a1f557a50f586de08da1f05ba176963f5",
    "docs/coverage/notes/research/frame/completion_pass.md.tsv": "fee5ce2789feaa846be14073dd62749b06021c72d77af48f047ca14896be49a7",
    "docs/coverage/notes/research/frame/cooling.md.tsv": "811a3e94112462f373f19d216a26c24065b12294dc66260473e6c8587044991a",
    "docs/coverage/notes/research/frame/counts.md.tsv": "ccbc45d3e1b340664025add7e4581a313b0c4720cd2172083dd95293c447eb68",
    "docs/coverage/notes/research/frame/cups.md.tsv": "f312572394f27f0496d0ad3d3edf8957c7598125b869af13a4131fc6e5b55bf7",
    "docs/coverage/notes/research/frame/definition_audit.md.tsv": "6405c11500623e943977cee8affc0ad44c7f5280106728474395b474836b9883",
    "docs/coverage/notes/research/frame/desk_limits.md.tsv": "3c645c6cf1f3964cbb32b2fd6c2c777e55584e6d549a8844225c7cc0ea18ec49",
    "docs/coverage/notes/research/frame/duration.md.tsv": "5b19d5f1653d8654bb252b1b723608e2342a3d2ea8c06df32a25f4526d140dce",
    "docs/coverage/notes/research/frame/enlargement.md.tsv": "f023d2fb5a006771a4c5c5b6107af7be5973089d63dfd3cc4eb26c349ce2247e",
    "docs/coverage/notes/research/frame/forced_price.md.tsv": "f7e6acfc96556f8805f1f4b6a04325981434ae9daa3f29d3fb8fb7b03ac191bf",
    "docs/coverage/notes/research/frame/gates.md.tsv": "fdd9df11acafafe32a03a0c0d43dc93cccaa71d5e29a9d77da5bdbe9cd4ab63c",
    "docs/coverage/notes/research/frame/graph_price.md.tsv": "85f56a33ce14376ead6e26515546892fd2493117e3ed2c91e51a600ab766ed87",
    "docs/coverage/notes/research/frame/growth/certificate.md.tsv": "9264ccf55f54d7073b97f3f725db60728654e198b7f9124ef1e5781fc6ed6618",
    "docs/coverage/notes/research/frame/growth/poles.md.tsv": "3c66ed7152c97e3fdb56facaaf2c7609b8b1c58f42e2a61d5e722c2626bca901",
    "docs/coverage/notes/research/frame/growth/prior/README.md.tsv": "870a0e1e6d7628e66980bb450f15c23f2e4a496ecf96c7bff2a9d6c77d896c58",
    "docs/coverage/notes/research/frame/growth/rate.md.tsv": "ebbdfd1042fadd4b79bf7383a90f4d7a3f131fd073ccf43b6758ebf77b798fb0",
    "docs/coverage/notes/research/frame/growth/reserve.md.tsv": "a05119c3d1c26029c93405bc1baea634881c11e53dce587a9a867eb0ca5ee298",
    "docs/coverage/notes/research/frame/growth/row_play.md.tsv": "c63b97b6431d3794071f4b996be9b7996de09ac71820fbd232d9527673e1e917",
    "docs/coverage/notes/research/frame/growth/stationary.md.tsv": "d31dec663de6403f91d3c789c633d30682a7b0c13b3c97b3595a95d462ffe63a",
    "docs/coverage/notes/research/frame/growth/two_wheel.md.tsv": "2ad2a7bb10388938f294d11fb183e163edd0d8c8b4b05ca8284606fe7450181e",
    "docs/coverage/notes/research/frame/keeping.md.tsv": "0928a3dfc2a1104b1733bc9880e82383beaca6f5321d95b5756d3e134f80b2f6",
    "docs/coverage/notes/research/frame/mask_budget.md.tsv": "df8d290b95bf1f84c17fecfc39e377c8241dc784f9eda08ed4bceb8de1ee421f",
    "docs/coverage/notes/research/frame/mix_price.md.tsv": "9650e9c9b3945300dc24f917ef0a2619f5ef9ee5daf1693aac1fb804170fee79",
    "docs/coverage/notes/research/frame/noisy_dial.md.tsv": "ccaf4a70983f4e72c41edd1367127da63d322c5a5cb878daf9adc13f338baf39",
    "docs/coverage/notes/research/frame/one_bath.md.tsv": "90642158609102117c953a730942e41cab5e0bd6bb9a24abc64ea3941b493745",
    "docs/coverage/notes/research/frame/opaque_registers.md.tsv": "e76f2a394623607692abbf13ed80e009d9b5d680b225dd00594c5c7ab51bf2b7",
    "docs/coverage/notes/research/frame/orbit_replay.md.tsv": "a3792e2c2c3a58ac7970a075a7c73bacf7eca806ec142344c8e91d05b08bf7ac",
    "docs/coverage/notes/research/frame/overlap.md.tsv": "b88b68d057ea9c936465e316259d088aecc818b12c0e4f0350a81a2f72606817",
    "docs/coverage/notes/research/frame/peeling.md.tsv": "7ef6be520eb078e476c2572f4eede887e67cfad28ccbbe937b6e026757c1e4a5",
    "docs/coverage/notes/research/frame/phase_orbits.md.tsv": "0436b10bd1b6cfd437433370fc9d1033c01611a57912e10d578708184f5b5bfa",
    "docs/coverage/notes/research/frame/point_checks.md.tsv": "5aeb2e0c9e74ddddab167ef3d7a63779a51c4a1a88db9ea1035901ca72123dfb",
    "docs/coverage/notes/research/frame/prices.md.tsv": "5b07c57c22c1ccbd5d71d6a20b277502f05122f60240b67baff8b42dc6d5f98c",
    "docs/coverage/notes/research/frame/printed-precision.md.tsv": "3234ce1a241dd25168e19178cd0d4b9764da1f5e5fb2cd67c880a467de98e69d",
    "docs/coverage/notes/research/frame/record_sources/README.md.tsv": "888d2c0612aceb54739fab0916dd5abf92397b8e73d2cf8c21051aa5c2e90523",
    "docs/coverage/notes/research/frame/record_sources/cache.md.tsv": "603f24efa3e5a78e6a19ac807cedf864cb498f4a97eb4355a53e231cf3192edb",
    "docs/coverage/notes/research/frame/record_sources/deeds.md.tsv": "ed10d9253149b7f7f3838125cd0efb3881a55461b100dc8cfdf9fc5178dec409",
    "docs/coverage/notes/research/frame/record_sources/escape.md.tsv": "973ac9e68c892fbb022eda3cc63b849fabefac6f57f1080538a5769203fd2c4c",
    "docs/coverage/notes/research/frame/record_sources/hierarchy.md.tsv": "8ddaa15f6f3d4883d28461ac19ddca32a27b98602998d562a52d0e10d627c331",
    "docs/coverage/notes/research/frame/record_sources/machines.md.tsv": "0c5eb69eb35588268d51cd071897377ec4910fca06f89c037b79381d50f89446",
    "docs/coverage/notes/research/frame/record_sources/outcome.md.tsv": "1ed8da4da6d23a5e85d7275c4b201485b413d4e11ddac47dcf306d02204912af",
    "docs/coverage/notes/research/frame/record_sources/revisions.md.tsv": "61f699143f53d8056e6252ce09446443fd1d1bf02aa0b82e27696acbabac72d8",
    "docs/coverage/notes/research/frame/refill.md.tsv": "9d4e57f0ee6c232fcc4a7cd889b5881103c79c1cba135524eecaf37eb0870d37",
    "docs/coverage/notes/research/frame/refunds.md.tsv": "9e04a668538cb5479bad9fea18300e499db74536c604457e92ef564af15a9de2",
    "docs/coverage/notes/research/frame/reservoir_limit.md.tsv": "1a91ace0482b15b6f507ac46fc007b4b51a39d279eec977702b316c6e7c93177",
    "docs/coverage/notes/research/frame/scans.md.tsv": "1c52d82512ca6db178dc3559969aa285d41db076d8052db4ff534e5e0e125ceb",
    "docs/coverage/notes/research/frame/scope_reviews.md.tsv": "32546544518f36e61ba840c0ed60a9ff739be8880a58c941a58cfc53003c4253",
    "docs/coverage/notes/research/frame/signed_reserve.md.tsv": "ff6ee2ae932ef7275a796101fcdc05624bd6b58bd5b4e328d4195ec210640371",
    "docs/coverage/notes/research/frame/stopping.md.tsv": "eb11c3aad2523e1d9bb70999b373823e4e5020e6027fbf5d6d517d226b912147",
    "docs/coverage/notes/research/frame/strips.md.tsv": "77236b5a0d4ff46d50432b031fba53d9c9a7fb91d5990492830e3ef599b75a6f",
    "docs/coverage/notes/research/frame/synthesis.md.tsv": "81cc60f8016d198ff814c70cf4f9c56119f363b28d6ad2445f9f956674129178",
    "docs/coverage/notes/research/frame/thesis_consequences.md.tsv": "1826756d1497bb01b4bed3c23deb0437719205970b420122996e98e10e62ec0e",
    "docs/coverage/notes/research/frame/tree_stocks.md.tsv": "044b71ed59eeead3642ca03a2fcfea645892e9ce6fd40c48a51f0fa1dab0eefd",
    "docs/coverage/notes/research/frame/turing_source.md.tsv": "0fea3a93b8bd31aebe1bf1bc8a9f6a187eaf84668e672665bfcef2299e2c1197",
    "docs/coverage/notes/research/frame/two_ages.md.tsv": "209835fc19c3918e42bf920e9e10566cc58d257a8d90b9ba9307031f34b8b778",
    "docs/coverage/notes/research/frame/visit_reduction.md.tsv": "bc23cef260580ae9903590bcba9a97a713c018b619007748be2ea4d4d4b5cdce",
    "docs/coverage/notes/research/frame/weak_rate.md.tsv": "8432757f57883a555a096bb6d9f595f240cc09b099fe4edf63a5bc4447982c49",
    "docs/coverage/notes/research/frame/whole_step.md.tsv": "33d452fd4c96405d0e69f80dd575ba4df1b2089a77b81876629fb8bd54acb210",
    "docs/coverage/notes/research/frame/width.md.tsv": "e1020ab516f0e16bf668fbdf0c70d0fc31ae4c581863d170bb800185d21b40b3",
    "docs/coverage/notes/research/papers/archive-review.md.tsv": "cd445667fdff49728b6f62a64e152001c75c1a23267da2ea49d4d058d886e6dd",
    "docs/coverage/notes/research/papers/heat-audit.md.tsv": "78e72676c4a222ce65497f08ffbf7ede6f429a42fad8920b8439bc38b9957e14",
    "docs/coverage/notes/research/papers/heat-sources.md.tsv": "8d69c40e73bbbbeb8839548deab37a36a82fd14c24c84fbb6797ec6cea5e1050",
    "docs/coverage/notes/research/papers/review-map.md.tsv": "e6c5cf46ba85f1c736794872fb5abb84b0af9208194fff78bce2730aee7ade24",
    "docs/coverage/notes/research/papers/reviews/collapse_models/README.md.tsv": "6d75adcaceb9bfebf7d7de7c0d7244e9437f4528043b036f77b2c3ed3080289e",
    "docs/coverage/notes/research/papers/reviews/machine_models/README.md.tsv": "d75db8fea6a2415c0fccc7fafd7e3fdd51537302289f31e891a8b5f87b6f858c",
    "docs/coverage/notes/research/papers/reviews/pebbling_hardness/README.md.tsv": "2ccbb31cd575ecf0b7801bf2ce4056688c73868e8197eaac089563e7fdd7589e",
    "docs/coverage/notes/research/papers/reviews/pointland_sources/README.md.tsv": "eff021671f3d9f0f9062bb624ae52de9dc7c48383f3588276e96e7958acbeb5f",
    "docs/coverage/notes/research/papers/reviews/reset_experiments/README.md.tsv": "52eb61b059519991825d4f5a44b92e840f921ec7d91c6690b8c7386bc55b0983",
    "docs/coverage/notes/research/papers/reviews/row_116b/README.md.tsv": "392c6ee771177e84a57b0be470c795cb42c59b37bb4f3b3cca56483e3c72fbdb",
    "docs/coverage/notes/research/papers/source-check.md.tsv": "8a0558010af8028ad264dd73144683c493afc3642f1c1eebb75f3e22a98ef0e3",
    "docs/coverage/notes/research/pointer/amendment-1.md.tsv": "2cea975cf524cdecbe31ab21ec2d992415e999237883d64571cdeccf2a063ac5",
    "docs/coverage/notes/research/pointer/amendment-2.md.tsv": "bcfcd64087b7c285a8e01e7d0754a43029d0f656a7b58445c4654469797337b8",
    "docs/coverage/notes/research/pointer/amendment-3.md.tsv": "0243682484fbf6365a233dbb55a23adf8bbb49803c9cde5c0de023f09d786c98",
    "docs/coverage/notes/research/pointer/amendment-4.md.tsv": "d7d57b296b533ef217f50eda54fe7686988143d66fee8dfd1f076bf0910eec6f",
    "docs/coverage/notes/research/pointer/amendment-5.md.tsv": "a980169c7c3daec933a5dd50934b44adc657535606d41226c5a13b21e94e45f8",
    "docs/coverage/notes/research/pointer/paid/README.md.tsv": "7f53b195cec6b0d9d611cdfd2a84945279afa83b85345c599bddec3e4124e423",
    "docs/coverage/notes/research/pointer/protocol.md.tsv": "58d437f000299830a2a5ebddaa32952935dfd405c14033db47884b0326d8aa96",
    "docs/coverage/notes/research/pointer/replay.md.tsv": "fdbf0b9b047c33d126aa05df3cd03606543b60f7004821dcfa03f2148805bfa4",
    "docs/coverage/notes/research/pointer/results-amendment-3.md.tsv": "9c800c05bc08ee2ca6139171ff58af35b53fc813b19696b06962abb213ba25a4",
    "docs/coverage/notes/research/pointer/results-ct.md.tsv": "d74bb2e5c5166da2bd8d0184b95b69cd96db90c0ff7c4eeed62cab31ff83e20b",
    "docs/coverage/notes/research/pointer/results.md.tsv": "dc76dc05c5339637c38719657d333db9a4b137a01929d9c7abc0023d1752cf79",
    "docs/coverage/notes/research/policies/protocol.md.tsv": "bd1cc46065cfe6cb8206b078f857afb1f371e4ae1734d067823fc7b8f97689b9",
    "docs/coverage/notes/research/policies/results.md.tsv": "dd414032eb39c36a0e95e7a84f5c406ddf7b9f2fa8cfe926aa0e43c52736fd38",
    "docs/coverage/notes/research/renderer/README.md.tsv": "f35e1b47630a2d6ed420db0c75aab6382b683656d06cc2070216494616d1fb5a",
    "docs/coverage/notes/research/uncomputation/README.md.tsv": "1a3c778b9f081167752130e0d39ee5e506d7abfcf3972593aa71249f4935985c",
    "docs/coverage/notes/research/uncomputation/algebraic/README.md.tsv": "15ea4ebfcf962d138b39aeb6b7dbc1c333c47b25ccefcd5cb37db5a95d9665c4",
    "docs/coverage/notes/research/uncomputation/algebraic/chains/README.md.tsv": "2481eac014cf6ff889c34b62e8b38b1f1be408b9b8463d9fe99bd80c20bcd5e5",
    "docs/coverage/notes/research/uncomputation/algebraic/chains/logspace.md.tsv": "d6dc9d1e0638b4a6ef45ea9e0cc45842c2a05150acf737baa89541761571c953",
    "docs/coverage/notes/research/uncomputation/algebraic/chains/tables.md.tsv": "45bebdc5b85c60a17a88d97e5d1ee6f634f62a0b8b05700d9edbf9fbc5190349",
    "docs/coverage/notes/research/uncomputation/algebraic/out/table.md.tsv": "4dfacf4c7138b12900bf4e15e9c7631444d18811cd671110e793782f3494ea03",
    "docs/coverage/notes/research/uncomputation/algebraic/three_reads.md.tsv": "be634626bc7019e314dc6c303846e5d868d2faf6960b697695b43d22d328a51c",
    "docs/coverage/notes/research/uncomputation/benchmark-protocol.md.tsv": "729cc4e6ee48af58337eeb4ad5d3444ea43701a747099b5f9cc114082a073ef4",
    "docs/coverage/notes/research/uncomputation/branching-results.md.tsv": "ba7ef3355a02b6522e4758d6c2679895d74a086895a3cd5d28de71a0e71032c1",
    "docs/coverage/notes/research/uncomputation/decomposition.md.tsv": "67c1f415551847cf4ac2b2353c3b343c893c50761198860161180f73cba15b3d",
    "docs/coverage/notes/research/uncomputation/decomposition/graphs/grid_clock.md.tsv": "ebc6246c3c375e2888f57c2200ea4c249b4c5c61009c53dc47ffd614d399aad8",
    "docs/coverage/notes/research/uncomputation/decomposition/higher/README.md.tsv": "a5d16807e7b09b4bf496430e93938511479439c498f9e6d81d036804efb22545",
    "docs/coverage/notes/research/uncomputation/tree-clock.md.tsv": "1ff8dc4b54910ab8d4161e7238168efbcc04eb4c45db07a106031413be7cd89e",
    "docs/coverage/notes/research/uncomputation/tree_clock_tools/README.md.tsv": "31e90e1e90c22887b56e505df645edc10764d1cc8f094d967636419655e66c45",
    "docs/coverage/notes/research/uncomputation/tree_clock_tools/four_roots.md.tsv": "30564c96d504594d36c758b4de7bb90a5cfdd54a4720f4684b9242e9c3dc6417",
    "docs/coverage/notes/research/uncomputation/tree_clock_tools/slot13.md.tsv": "3fdddf34f024082ef1687762d805673ff37fe511a0239cea0790d3b79faa010c",
    "docs/coverage/notes/research/uncomputation/tree_clock_tools/slot_bound.md.tsv": "f267c74946380edd3744cf13a0f51c05ae1caaf11d814e6508cd7d43d48ad8ab",
    "docs/coverage/notes/research/uncomputation/tree_marks/README.md.tsv": "76acdcca68d2aa1c0c5ad8db458520b833a9e73bffdb57dfa0929cbc24e744e3",
    "docs/coverage/notes/research/uncomputation/tree_marks/census.md.tsv": "8348d556b126035f2fe423f2eeb27b301a06e1f567227dc02859fd9d0a12d0b7",
    "docs/coverage/notes/research/uncomputation/tree_marks/clocks.md.tsv": "a1f5623392004551af174277b5fca04284525cda73687d2e6c8b3b976ff12ee8",
    "docs/coverage/notes/research/uncomputation/tree_marks/cut_price.md.tsv": "d330d81f94615cd2cbfaa648076903b8da9695a449da513eb99ee837b3993903",
    "docs/coverage/notes/research/uncomputation/tree_marks/diminish.md.tsv": "4e6a3fe979fcb3f8f93207d0492d53e66e93cc4ecbccefb6b90f7728e1eab05c",
    "docs/coverage/notes/research/uncomputation/tree_marks/gaps.md.tsv": "81876588029a31c294c39ce806356bd7740d59d9d397641d1959dea8f4adb3b9",
    "docs/coverage/notes/research/uncomputation/tree_marks/marginal.md.tsv": "ef930ea68780908225e3adc9f365259aa95f9d9b937a9c714ada6d7067b5be53",
    "docs/coverage/notes/research/uncomputation/tree_marks/speed.md.tsv": "6bb7eea405c51b82359b98bc693494a2ace037c9dcfc619e933976f64d34b688",
    "docs/coverage/notes/research/uncomputation/tree_marks/turns.md.tsv": "48a7b3ebf23490a16f4075415fe4c1346f1d08a6e1e22d64e3c4eed41f3c2fd5",
}


REVIEWS = {
    # Check this independent route before the long certificate searches.
    "PHASE-CODE": Review(
        "726288567603aff3d08e93f549a5b4912298022d0b4ec8363931b75136c49605",
        PHASE_CODE,
        replay_phase_code,
    ),
    "PHASE-ORBITS": Review(
        "a7cea61053c2927946d4b3dd13b9c21e0f09cd4bba64aa6936d1becd57e8ed8b",
        ORBIT_EVIDENCE,
        replay_phase_orbits,
        requires=("PHASE-CODE",),
    ),
    **{key: Review(scope, WINDOW_EVIDENCE, BatchReplay("research/frame/check_windows.py", key))
       for key, scope in WINDOW_SCOPES.items()},
    **{key: Review(scope, JUDGE_EVIDENCE, BatchReplay("research/frame/check_judge.py", key))
       for key, scope in JUDGE_SCOPES.items()},
    "L-55b": Review(
        "b16d6406fa07a90792ac9a54dba1fc6a0a4d354c2db05836c96add3dcd54e8a1",
        REQUEST_EVIDENCE,
        BatchReplay("research/frame/check_requests.py", "L-55b"),
    ),
    **{key: Review(scope, STOPPING_EVIDENCE, BatchReplay("research/frame/check_stopping.py", key))
       for key, scope in STOPPING_SCOPES.items()},
    "L-91": Review(
        "f28d91217bf67e12104548ccdac86d0b20e8ec32ce917145fd1eae03abaec239",
        CHAIR_EVIDENCE,
        replay_support,
    ),
    **{key: Review(scope, THERMAL_EVIDENCE, BatchReplay("research/frame/check_thermal.py", key),
                   requires=("L-91",) if key == "X:thiele_machine_math_spec:spec:quantum" else ())
       for key, scope in THERMAL_SCOPES.items()},
    **{key: Review(scope, METER_EVIDENCE, BatchReplay("research/frame/check_meter.py", key))
       for key, scope in METER_SCOPES.items()},
    **{key: Review(scope, COUNT_EVIDENCE, BatchReplay("research/frame/check_counts.py", key))
       for key, scope in COUNT_SCOPES.items()},
    **{key: Review(scope, COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", key))
       for key, scope in COMPOSITION_SCOPES.items()},
    **{key: Review(scope, SCAN_EVIDENCE, BatchReplay("research/frame/check_scans.py", key))
       for key, scope in SCAN_SCOPES.items()},
    **{key: Review(scope, STRIP_EVIDENCE, BatchReplay("research/frame/check_strips.py", key))
       for key, scope in STRIP_SCOPES.items() if key not in STRIP_PREREQUISITES},
    FIVE_CLOCK[0]: Review(
        "0588ffcb524ba179a3a6573709102a4346fcf87098b26304b776b49dc0fa66a0",
        FIVE_EVIDENCE, replay_five_clock, ("L-T30",)),
    FIVE_CLOCK[1]: Review(
        "ecb119ff399f5a2079fcd514628bc3087146e92411184cbc1cb9da948a787b33",
        FIVE_EVIDENCE, replay_clock_reading, ("L-T30", FIVE_CLOCK[0])),
    **{key: Review(scope, PEEL_EVIDENCE, BatchReplay("research/frame/check_peeling.py", key))
       for key, scope in PEEL_SCOPES.items()},
    **{key: Review(scope, CUP_EVIDENCE, BatchReplay("research/frame/check_cups.py", key))
       for key, scope in CUP_SCOPES.items()},
    **{key: Review(scope, GATE_EVIDENCE, BatchReplay("research/frame/check_gates.py", key))
       for key, scope in GATE_SCOPES.items()},
    **{key: Review(scope, DESK_EVIDENCE, BatchReplay("research/frame/check_desk.py", key))
       for key, scope in DESK_SCOPES.items()},
    **{key: Review(scope, PRICE_EVIDENCE, BatchReplay("research/frame/check_prices.py", key))
       for key, scope in PRICE_SCOPES.items()},
    **{key: Review(scope, KEEPING_EVIDENCE, BatchReplay("research/frame/check_keeping.py", key))
       for key, scope in {**POINT_SCOPES, **KEEPING_SCOPES}.items()},
    "TWO-AGES": Review(
        "680aecbe7e6e109b53e07fb8d831dfc8e16f3311ad6ba08bf9002a0d05222fa6",
        VOTING_EVIDENCE,
        replay_voting,
    ),
    "L-91k": Review(
        "fdd92759ed474dfdbc22cdc59aec1e3697dd6a5718ab5bc8a205760fe97a5e43",
        VOTING_EVIDENCE,
        partial(replay_comparison_claim, key="L-91k", cases=(
            "tests/test_reservoir_ages.py::test_three_ages_share_errors_even_with_forced_writes",
            "tests/test_reservoir_ages.py::test_one_ballot_loss_causes_a_rate_ceiling",
            "tests/test_reservoir_ages.py::test_quantum_start_matches_diagonal_companion",
        )),
        requires=("TWO-AGES",),
    ),
    "L-91n": Review(
        "fb365fa07b798db4cbb0b37e25afd6a9bb6d1951b34312ed18997b3c10b7b21b",
        {
            **WRITTEN,
            "monograph/crossing.tex": "ede6ce70f9a68056378722ccabfae11fba38c363e7cd016558f3d8b1b9ce108f",
            "research/frame/Crossing.lean": "dad6cb849dabf5689f94c9fa839010e32c858eb4143f92422d6402f0c6ca8eab",
            "tests/test_crossing.py": "dadd41a7e83ad58e16d5cf3172698fb2b741fbfbb487c987fc6c5f27426c50e4",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        replay_crossing,
    ),
    "L-91o": Review(
        "075c7c74871970f6027012b02296951a7040ee99e5c84d2cf00b0305874fb669",
        NOISE_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91o"),
        requires=("L-91n",),
    ),
    "RESERVOIR-LIMIT": Review(
        "de915ea54465c22b144cb36ce6a2506956d3d39eaab6a89a983c3a02467a8841",
        DEPTH_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "RESERVOIR-LIMIT"),
        requires=("L-91o",),
    ),
    "L-91p": Review(
        "b3278b03b74bdca8003468a64644fd4b527572ddda809632b7ef62731f0ddeb1",
        DEPTH_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91p"),
        requires=("RESERVOIR-LIMIT",),
    ),
    "L-91q": Review(
        "2fdaad3d83f53f100239f936001b3cf1a4bca5c7b6d99c2de4a1f047ede6ad4a",
        READ_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91q"),
        requires=("L-91p",),
    ),
    "L-91r": Review(
        "aee6aede12686c34ee4e0a746acc0386811b7967450b26af79475bddb707aee6",
        SIGN_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91r"),
        requires=("L-91q",),
    ),
    "L-91s": Review(
        "961407e23cb95fa0852435a347a878c5b09abaacaa8bea24d9a3d21435f3e34f",
        SIGN_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91s"),
        requires=("L-91q",),
    ),
    "L-91t": Review(
        "5ed00d528e52fbe4f834f30f6e223c576b08189fa1b538dfa994f398787bab01",
        SIGN_EVIDENCE,
        BatchReplay("research/frame/check_read.py", "L-91t"),
        requires=("L-91q",),
    ),
    "L-91m": Review(
        "d1c7a53260b0a6ffd69fafb8be41fe7fc9e4bad490690fea24078f702c0a84b7",
        {
            **WRITTEN,
            "monograph/mixed_delivery.tex": "3a153949d5f440a0194d70820ed93870be227dabe3859cfba493eba9554d7047",
            "research/frame/MixedBasis.lean": "bb51dbfc801d3fbcede4ff61fbacbd6b57fc306c2b79d27419369b3c77ff6310",
            "research/frame/MixedPort.lean": "d441af61e50ef6cbee4ef269e914dc99e63ae2f9fd882c453afd3f79c70b56c8",
            "research/frame/check_mixed.py": "2bc8b2213d4c9a7f7bb0e3fb0119b951642514834cc51f015a56e0b22d985393",
            "tests/test_mixed_delivery.py": "fb0e7a1ba0c6eb6e791ab090c4ecfc16464eb2422a89646cc07e49cb4c4634d1",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        replay_mixed_delivery,
    ),
    "L-91l": Review(
        "d9154a9fbdaffdf3864c7b86087f436a337d5e588990839c74e0dc7436f3f20d",
        VOTING_EVIDENCE,
        partial(replay_comparison_claim, key="L-91l", cases=(
            "tests/test_reservoir_ages.py::test_card_independent_one_step",
            "tests/test_reservoir_ages.py::test_joint_chain_including_wrong_votes",
            "tests/test_reservoir_ages.py::test_two_ages_and_old_full_state",
        )),
        requires=("TWO-AGES",),
    ),
    "PHASE-CUT": Review(
        "288323d530ddd7317129595ea77b78589ba65a6eca20d8827ea75008bede5986",
        PHASE_CUT,
        replay_phase_cut,
    ),
    "PHASE-GENERAL": Review(
        "9e47b695909b7fda2bbbca80a94bfeca7983fb6b0dcef51f01832443b89e733c",
        LIFETIME_EVIDENCE,
        replay_phase_general,
        requires=("PHASE-CUT", "PHASE-CODE"),
    ),
    "APPOINTMENT": Review(
        "18c2f486f0b979921064388267907edc4d6924a2bbb67f8b4dec34f59d9a66de",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "tests/conftest.py": ROOM_EVIDENCE["tests/conftest.py"],
            "monograph/appointment.tex": "3f0a714cd9477dc9f06601f73ac56443427ed582c57df0eddfba2ff9d0f816d4",
            "research/frame/Appointment.lean": "2ae14a21a583610bdb6aa5a705ef1d3d51c1dcfc03d70636a683af77f18aaf4e",
            "tests/test_appointment.py": "08ff00b2ae2f1563fedfb6c790f29fad3445738b6c3fd315917c37589f036dca",
        },
        replay_appointment,
    ),
    "REFILL": Review(
        "f9d9ea08e49119343bb7db6a1c2235bf78f9464876597bfbb44b5c7916f0dbb2",
        REFILL_EVIDENCE,
        replay_refill,
        requires=("PHASE-GENERAL",),
    ),
    "TWO-READS": Review(
        "46288bf94b441b67fcbcd397f7b1fdea7a615691a5be1fded0937ad1f13854b6",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "monograph/chain_reads.tex": "d758871e9c3f3442ebeffc5fa2e98b4b69bfbf1f99a7e16454fe2251e16e4155",
            "research/uncomputation/algebraic/chains/AffineChain.lean": "b92616c486642802e44951cadd17427c40ec8e558654e26609b85f6ff59e005a",
            "research/uncomputation/algebraic/chains/chainprog.py": "7ba403dc687c5cb7e25d46accf6502ca092fa3c1584da4d6d20dc83f8ae4ed21",
            "research/uncomputation/algebraic/chains/strip.py": "6424d4e9f85fc584d84b9c9b5d27ed7857a3a1def97bb079116e7918013704b5",
            "tests/test_two_reads.py": "b9fc81e88791109b249b44d8ea77e9cbdbdacbdc68518ff7f446abb28a05b630",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
        },
        replay_two_reads,
        requires=(),
    ),
    "BINARY-CHAIN": Review(
        "994c0bf3817150570c6559378d18250d8492e2e79f0fbfbaac49ce76644d9439",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "tests/conftest.py": ROOM_EVIDENCE["tests/conftest.py"],
            "monograph/chain_prices.tex": "25c546abdd00e7bbd43901646703c9caafc638958285bd8dedc7c010dcd32f9e",
            "research/uncomputation/algebraic/chains/ChainPrices.lean": "5017b425f5834aedfc7a6bace9a2ddd19d741cfea81a223bee7be84586d19cca",
            "research/uncomputation/algebraic/chains/chainprog.py": "7ba403dc687c5cb7e25d46accf6502ca092fa3c1584da4d6d20dc83f8ae4ed21",
            "research/uncomputation/algebraic/chains/onebit.py": "0dbf2d505ac8793347783da810caf701f8d6b0556e783639fb5ec561aeb23eb4",
            "tests/test_chain_prices.py": "15f96955d997a7a54179576f11ca5d6ffdebff6aa37e85f3be06d0af834b4283",
            "research/uncomputation/algebraic/chains/symmetry.cpp": "0f9087547422182e47e0d14229ff0f52f62d77d838d5d337e3a6ef07a0505441",
            "monograph/binary_chain.tex": "32cf892a5dd1a4b096399ff1213b4b698dc2ca5e4b594914aa307e8f59b8aa8f",
            "research/uncomputation/algebraic/chains/BinaryChain.lean": "676eaa61f0e721c60bbeb30e02a13c075eadae5dd6b8cee70181a454817b8e27",
            "research/uncomputation/algebraic/chains/blocks.py": "b5f22e33275d71af2dae0cf55e846544068ae48accb54312fc947cc4ebc7c125",
            "research/uncomputation/algebraic/chains/README.md": "73436e689806a690adda3a89c2369e9e267945f39fb9a3e959dc121f37ba81f8",
            "tests/test_chain_blocks.py": "a4655b57fe8bb9b87dee380d8aa33f09f56a98d1f11b6177cb644cb22b221220",
        },
        replay_binary_chain,
    ),
    "TREE-CALLS": Review(
        "e62bc6947d90701f2218cdc80147ec53467ee9bb996e010a89084a60049ed8b4",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "tests/conftest.py": ROOM_EVIDENCE["tests/conftest.py"],
            "monograph/tree_calls.tex": "1801175545af341a1688ee5e9c2168e553e65f5267a231da20d280dd945b7011",
            "research/uncomputation/algebraic/Calls.lean": "56f504acd604134ac328460da93e47af04d948bd611853c90b8279bf9b67d857",
            "research/uncomputation/algebraic/regprog.py": "fb0c20cae0ec9387f49707b60cd3ff5ee06e6533a328f743b2bb633ba92e78f3",
            "research/uncomputation/algebraic/ThreeReads.cpp": "4bfe7f7f909bd4d7659424f3ac302560e375713285f285796a991e7620bd2478",
            "research/uncomputation/algebraic/three_reads.md": "561057e5b66731046ea09dc0c7083546481515174635915b407daeeecae8627b",
            "research/uncomputation/algebraic/three_reads.py": "9250ff5246623eeecdc9aac26d71b00b47007ab580cb983c4c80ea4993b1f974",
            "tests/test_three_reads.py": "70812d8ef786add476cc220765f86be9df8e38860476a00b4fcee0c14b7aae01",
            "tests/test_tree_calls.py": "0628e7660c319b13a52ff7ab81fe78dc84cc5bb9d29f44e131599acf9efaaa31",
        },
        replay_calls,
    ),
    "TOUR": Review(
        "a8ff78e8c61bd2bafaf7ccf89ddf540621f2b7e1cd79698f296546bf4af0643b",
        {
            **WRITTEN,
            "research/uncomputation/algebraic/chains/logspace.md": "f09ecc298740a28b6ea9f77bbd273d50b764db1806e21e1818f1a2ac73c134cf",
            "research/uncomputation/algebraic/chains/logspace.py": "ae75cc1acb328329701789484499ac953ecf9279604ebc09299fa8ad045ee277",
            "research/uncomputation/algebraic/chains/bit_tour.py": "8b91de2ed8d0ef4482b80885824f10cd16512622b9562cbd544c58f9cb7bf70e",
            "monograph/chain_tour.tex": "0f99b03f651be46249cdbc2bd9c9dd26fa76dceb227faabe3fe3d34f77709b58",
            "tests/test_bit_tour.py": "b792a4707eb4fbf3454088c93f60359c74f305c06695dd23af63b0e1c9c501ba",
            "research/frame/ChainTour.v": "311e43a95ca4f006f2b3a472cdf76599cdc43210166d9092060c02d132370813",
            "research/frame/LocalTurns.v": "49644f496e00e206d784e8ca851c5adbfea00510e3330609052f7b586e93f112",
            "research/frame/Spokes.v": "e74e6d437b5832389febe4fa82ac380c4e5b3e531a548673f531c1916a90caf1",
            "research/frame/Wires.v": "504059cdad1c50bffa6acda7e593d18935f4a7a58e25c1619f580f6a7100c80c",
            "research/frame/RegisterBits.v": "6f6de3836a989698e1408841cbef1bd02b34115b55db713b847a6cc5271c900f",
            "research/frame/WordPath.v": "f07d04836992255e1d972efd793a42d0bf338e5fc5353749e37cd4636f6777c5",
            "research/frame/TourLayout.v": "3b763e7b037fdea95983c05214311bfad545c17525a57ea574882d552d32c961",
            "research/frame/TourProgram.v": "348d2e3e1da483be2ca941010b9a75a494c3ab3f2bf51705670123583ce4baa5",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "coq/kernel/foundation/AxCore.v": "206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382",
        },
        replay_tour,
    ),
    "DIRTY": Review(
        "2ecbfb429e81a9076d0ec0ff058da8a161afab48b06e65e039e008a5dccd9277",
        {
            **WRITTEN,
            "monograph/borrow_counter.tex": "b40cfb704a0ddee3d080eafa871e7c258d54c7df17656b147fc5a525ee55f12f",
            "research/frame/BorrowCounter.v": "77268aa00d7315253fe6e2e3220146ce25b440a335e5d45a5cf5a70e67bceb59",
            "research/uncomputation/algebraic/chains/logspace.md": "f09ecc298740a28b6ea9f77bbd273d50b764db1806e21e1818f1a2ac73c134cf",
            "research/uncomputation/algebraic/chains/logspace.py": "ae75cc1acb328329701789484499ac953ecf9279604ebc09299fa8ad045ee277",
            "tests/test_borrow_counter.py": "02a06713ee4b01ef6ccc24c66c2f3d6af26971098ad7cc9e86db0364a2db2f1d",
        },
        replay_borrow_counter,
    ),
    "COMPILER": Review(
        "80941718b00fadc91468d87867e03d5fb6df1eae6cb6df823791137a56cf31ed",
        {
            **WRITTEN,
            "tests/test_compiler_replay.py": "b3600616fa61ffbc6a07b0e8c7fedbbdfa4157eeda1b7203a1b7c12d51edac66",
            "tests/test_research_handoffs.py": "888fec60da1eb44d94f9e6121da5858e00ca63bb289ab9fb3e1154f47137c49b",
            "monograph/checks/ch22_mixexact.v": "744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151",
            "research/uncomputation/README.md": "54ec32df622412512d501cb3b185e511921b6979279f338999979084297739d0",
            "research/uncomputation/benchmark-protocol.md": "9c9714b525ffe7665d003ed3c6f042b5c0cb4fb56e5e18b30ce46f874bb5ce9e",
            "research/uncomputation/branching-results.md": "5359107f5d287046e8ba779dfce557dd62602d23652198edac14323ddb0cd20f",
            "research/uncomputation/prepare_baseline.sh": "85ed5ccb330df9caf67440a0d32825e13ed3be28af36dc5076c19a544b262fbd",
            "research/uncomputation/replay_compiler.py": "07108bc9a26714e70ea4590f5686e19c974f52e3a62e997ef8b5f479bf78fea2",
            "research/uncomputation/bench.py": "2c8fee3a381e7799051cf00afb867dced02eb61f75aeaef76d8d949828b996c1",
            "research/uncomputation/compile_qasm.py": "ff5b03efabea703e5ae08eeca94c3dec42c066d299a33c1e7f84daeff9986616",
            "research/uncomputation/carry_lookahead.py": "7ba6f4402efb96124f46525d4fc1ef9b1b81ab7f458e248589919a0290ed1863",
            "research/uncomputation/carry_unqomp.py": "26e4dc5732443b5c7358b234e1a77e44267d1d50c3234fbf651ddb11d6c3204f",
            "research/uncomputation/compare_unqomp.py": "9c74b45d733bd257e204996155143924a78af65949d9a4212e786dc57df5a4f5",
            "research/uncomputation/measurements.csv": "f5c7c996cf5c9c3d96a41108cad29c88685e692d6e97033bed280d92fec2a999",
            "research/uncomputation/unqomp.csv": "144387e60f830abb6a7096145ee59e033fb39760d638fd8c18dcfd86f93a0db0",
        },
        replay_compiler,
    ),
    "SERVICE": Review(
        "7da929ab7148e616b692af2bb0fdc32529f0865726acf6b22c2dcc71da1a10ee",
        {
            **WRITTEN,
            "tower/receipts.md": "d85c40d62464c1a6522feaf51934b35a36679f5103088716042337d252dbf538",
            "tower/engine.py": "d14aecfd2a3cf7fc82f402cdb2dca9095b7b63b8014cb722f83f8194b773edea",
            "tower/receipt_service.py": "047acda46a5c86a79c6be311e1cbcf8a6059cad36aee04dd29b97c5a01c23ef0",
            "tower/examples/receipt_trials.py": "1201f533cafecad29b480ffa5e439e46d3a31c7100382684c45b1c4dc8ef91a5",
            "tower/examples/receipt_trials.json": "5a864fd462d91d6716994d52f7cb2abba79e3d9d8a6d7c875ca5e7162db723dc",
            "tests/test_service_delivery.py": "86132a6b735d63da8a2b62fb93801cc223b9b4f8259986cfcf8827c06499a2eb",
        },
        replay_service,
    ),
    "REPLAY": Review(
        "e2fcfa43eca388472d9eda2dbb092cb51c7dde5d014ccd3b524f17f4e5072c3f",
        {
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            SETTLE: "1812cfc9417491e3dcea0d2b6a61c38eff500e9a6c021f95138ceae43c1c7fe6",
            "research/uncomputation/decomposition/ch22_settle.v": "9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
        },
        replay_settlement,
    ),
    OUTSIDE_ROOM: Review(
        "751b7af151f205b757a9a964bf18d52747c0852271187e26e02cd19cf29a9f27",
        OUTSIDE_EVIDENCE,
        replay_outside_room,
    ),
    "L-92d": Review(
        "c0b0a70456a68be85925520b4cfadbe89b641d3c564383f08484cd8e4a373e7e",
        {
            **OUTSIDE_EVIDENCE,
            "research/frame/button_room.py": "aaa685fe215fe03e2f1ced1830552626009fe407d6f033b201eedf952926208f",
            "tests/test_button_room.py": "fd3a44af9762d8d45b5be33c00aa6653f24fa1391bbb9699c08ba6590371a2cd",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
        },
        replay_outside_claim,
        requires=(OUTSIDE_ROOM,),
    ),
    **{key: Review(scope, DESK_LIMIT_EVIDENCE,
                   BatchReplay("research/frame/check_desk_limits.py", key), requires=deps)
       for key, (scope, deps) in DESK_LIMIT_SCOPES.items()},
    "DESK-GROWTH": Review(
        "b8d2beccf14e47a35f630ad85cfe87a4241ad16ca3921e68feb7f0746643aaa0",
        DESK_OBLIGATION_EVIDENCE,
        BatchReplay("research/frame/check_desk_limits.py", "DESK-GROWTH"),
        requires=("X:thiele_machine_math_spec:spec:desk-degree", "X:thiele_machine_math_spec:spec:desk-pole", "X:thiele_machine_math_spec:spec:desk-play", "L-92h"),
    ),
    "DESK-RESERVE": Review(
        "2c11ed4bb0eea114b512404c7786b71b49d5a660df549f4d65216834e7fb459f",
        DESK_OBLIGATION_EVIDENCE,
        BatchReplay("research/frame/check_desk_limits.py", "DESK-RESERVE"),
        requires=("X:thiele_machine_math_spec:spec:desk-reserve", "L-92i"),
    ),
    BUTTON_STATEMENT: Review(
        "bba7deaca9eca9b03b270292bcae6651ce3cf604f637fbc658cc1700ffbf5d60",
        BUTTON_EVIDENCE,
        replay_button,
    ),
    RESET_PLACES: Review(
        "dad50d9cf21ec5e5f147fa545acffd9c90c52af94720bce8cc9699caead27e30",
        RESET_EVIDENCE,
        replay_places,
    ),
    "L-92": Review(
        "a6a9457a928fd0d0521b3619261c33d3f26827051af8588a01db8426dd6151ba",
        RESET_EVIDENCE,
        partial(replay_reset_row, "L-92"),
        requires=(RESET_PLACES,),
    ),
    "L-96": Review(
        "19d037f8860b5c0f690451a5c09a7af60e2f7327554dc18ecfba75067a28e798",
        RESET_EVIDENCE,
        partial(replay_reset_row, "L-96"),
        requires=(RESET_PLACES,),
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
    GRID: Review(
        "6b0c08ce6373ba3874b728708179422b23055431d618b73415ee401d6a92c236",
        GRID_EVIDENCE,
        replay_grid,
    ),
    "L-97": Review(
        "bde698a12c3259356e66c92b8d217c76521327f26df8d25f2591ffea58ab3854",
        GRID_EVIDENCE,
        replay_grid_row,
        requires=(GRID,),
    ),
    IDLE_TRAILS: Review(
        "65792b2c9ab2d87c4f2d8b30a8eef718bdbb7e9032af394f388df899fdc9480f",
        TRAIL_EVIDENCE,
        replay_trails,
        requires=("LEVERS",),
    ),
    FINITE_LEVERS: Review(
        "e617d3e1e7c5d9d797cd01081afb0e4470f82240e1c616d1edb56fd70b975d91",
        TRAIL_EVIDENCE,
        partial(replay_lifetime, FINITE_LEVERS),
        requires=(IDLE_TRAILS,),
    ),
    ENDLESS_LEVERS: Review(
        "f138b533c8326085a8b70ea936825c3d2dcd5cb685fc1492356e67e167afb43e",
        TRAIL_EVIDENCE,
        partial(replay_lifetime, ENDLESS_LEVERS),
        requires=(FINITE_LEVERS,),
    ),
    "L-93": Review(
        "51db9c1ea4acb77ef6eebe1303b83be0d3a18a2e61d72f73b7024f00c75de4d3",
        TRAIL_EVIDENCE,
        partial(replay_lifetime, "L-93"),
        requires=(FINITE_LEVERS,),
    ),
    "L-98": Review(
        "c50637b22b409d3d10c388abd60cb8446a0c25e15ed76749f9906512432da07e",
        TRAIL_EVIDENCE,
        partial(replay_lifetime, "L-98"),
        requires=(ENDLESS_LEVERS,),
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
        "f64c7d952eb8abaeb57b5c2ea2cbb416e9ed60be9f6acaaa894461436e3025fa",
        {
            **ROOM_EVIDENCE,
            **SITE_EVIDENCE,
            "research/frame/Linked.lean": "9b40549c0c4fe752d6deab341e6bfaac6b6e6d64ff6b49d2b1961a989ef87f30",
            "research/frame/check_two_budgets.py": "2e9511b18426cc23c257dcd50b9fc8cba2262734d39531798395b3426c98707e",
        },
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
    "MIRROR": Review(
        "b819f2fe11ba3341163a8c4e153575bd12dcfaa59a03cab61f3d1061672fb31f",
        MIRROR_EVIDENCE,
        replay_mirror,
        requires=("PHASE-CUT",),
    ),
    "SYNTHESIS": Review(
        "cbeab9b6fa9b478bdf97125158b8674f0e6845b367b83b6ae08a850750938dfc",
        {
            **MIRROR_EVIDENCE,
            "research/frame/synthesis.md": "0e3cac5b3e793c0788c3f0cf8375eae908a8bfeada03a6d5775e1cd4b35ac82a",
            "tests/test_alarm_schedule.py": "b9fb82342da0d0f02962490540d69b483d1302a544b4a38fd069f4765f2c28d3",
            "research/frame/Alarm.lean": "82ebeebc03f6e3f19ecaf717ae64fd0aba80eabecf09aa08b8586f823faa988a",
            "research/frame/Schedule.lean": "fbea2f74d50ccbff9e22225c271b8ff5f7530c4ddd2a2a755e72c7abcf70f6ea",
            "research/frame/Clocks.lean": "9acaebfc89127234f523d7c50108d84c4df42af41ddcc894370ba27b62e572fe",
        },
        replay_synthesis,
        requires=("FRAME", "MIRROR", "PHASE-GENERAL"),
    ),
    "MEMORY": Review(
        "8a53c90f1c768c300da93d0f117edad39b207772353be56b37dce0de4d303cdc",
        {
            **REFILL_EVIDENCE,
            "research/frame/Waiting.lean": "a418609b36adffddcab7d6c612348319bf65d34da2c8347976d2c24c0721cb60",
            "research/frame/Blocks.lean": "797d3802cd5158d79a7319b513de1f2d8480454c903d52472d1c7da1e279c138",
            "research/frame/Keep.lean": "8c61c2e8a2a8e3a9ad51929b32edefd109b863c7acdf25e8daf1e2b93c414e30",
            "research/frame/Issue.lean": "6e04b01e7a79b5decf198e75668824a3c1cbe767c974158dc215b58f2df3fa04",
            "research/frame/Retire.lean": "cb2a8a33a3bb090993ebda06c8bb321acf28f115d443550645de71fb8de8375a",
            "research/frame/Boundary.lean": "52f1b3504c2290e307c6f8e72abe712efb57ce9022a5b63a3b6c2dfa371e5147",
            "research/frame/Window.lean": "84e7499002d26428d4c6c7d233dd6856a547b16e4e484e9230f08b36dcc736ab",
            "research/frame/Wipe.lean": "1ed179cc18d9cfb408ca2922d27f01ba927b0933b5d8d0678489a3935f5dd428",
            "research/frame/Flow.lean": "0d5c847c6b2735d2c5e3a3a802148682acfaa8475d87301f42384b04259f5036",
            "research/frame/Sheets.lean": "1f617d9ea5f18bb3cfa1684d316269284a4b9e328631f9b3f02e7d4cf6dd3e4a",
            "research/frame/enlargement.md": "758549e7cf1b0e2e9a154beafa6b65f735fad833e07b993f729d101603e514e3",
            "research/frame/check_enlargement.py": "04debf9293d6377960fef20b0071966699a15bde2dcc42991c8219879077bac6",
            "monograph/checks/lean/README.md": "67ee11e47d531766a5bc7cf13c4e7853c8e658b0f05d1567e7ce793fd1e655c4",
            "tests/test_enlargement.py": "bb39ff663ee8b6b915e91a9030e90acbea9a92deef38fe248e35eadc05337144",
            "tests/test_appointment.py": "08ff00b2ae2f1563fedfb6c790f29fad3445738b6c3fd315917c37589f036dca",
            "tests/test_room_budget.py": "c4981c6719531b3f8029f20bd856570e8ff84bc5f7afa4296dbcb124e79b4007",
            "monograph/appointment.tex": "3f0a714cd9477dc9f06601f73ac56443427ed582c57df0eddfba2ff9d0f816d4",
            "research/frame/Appointment.lean": "2ae14a21a583610bdb6aa5a705ef1d3d51c1dcfc03d70636a683af77f18aaf4e",
        },
        replay_memory,
        requires=("L-92c", "APPOINTMENT"),
    ),
    "L-90": Review(
        "8a962e933cc23484e28152fdc64e11ccd3dfe4e10b94b82c1aaec532398859ce",
        CHAIR_EVIDENCE,
        replay_even,
    ),
    "L-91b": Review(
        "d565458049eeeca2edb072c61a6daf75414ab09414b8a1d1cc3c981bb48548b5",
        {
            **WRITTEN,
            "monograph/checks/ch21_dephasing.v": "ac967ee4cf2fe755e503731adeb55b974501b80a7394b34527e9d25b8b94063d",
            "monograph/checks/ch21_blank_supply.v": "7dc8e768519e350472be71a3ef688cd99f3d8fde54c003d7269a3a90f6afee16",
            "monograph/checks/quantum/vendor/spectral.v": "a333e74d32d6f4e912cc499e824252409430b5fc0121c4c9826d76f63e5bc356",
            "monograph/checks/ch21_matrix_resolvent.v": "0ef9ab753ab948f7e14391d3769256760a5fadb3ec18dca42c2c370b2654d8b5",
            "monograph/checks/quantum/hermitian_resolvent.v": "84b079043b20aa2703ef5c434642b8ee2020a3f3db0b4c3b903566efb7e08825",
            "monograph/checks/ch21_dephasing_share.v": "e3bb1fd8c3f54088455aecc7fbddbb1a1d63a8066ee402fdff34df15519bd383",
            "monograph/checks/ch21_tensor_layer.v": "a790b934c857acf6cc10dabf553bfa8831f773381e35a90142563ce324c6eba7",
            "monograph/checks/ch21_dephasing_after_the_tick.v": "7eea09caea2e93e09633c4bd4e0ccdf0b19b83a13550d60a79733918d21d816e",
            "monograph/checks/quantum/entropy_from_matrices.v": "bf8aa1b5f2342e3590fa9387882437a5ab2df018475fd1614d4719c8c3feec70",
            "monograph/checks/ch21_dephasing.py": "417a9050c52a648b9b50cb00f2a383e696e54ac132d9bfb27197d6ce073bf477",
            "research/frame/check_memory.py": "62ada1af5ec9988cdeb158afd5b59ea7c99a4c540de02cfc8f27336e64989af5",
            "tests/test_memory_reports.py": "765a0081ef77cb765344a5aeb171e8c8918e860c2ae09425a04295916dc2e357",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
            "tests/test_room_budget.py": "c4981c6719531b3f8029f20bd856570e8ff84bc5f7afa4296dbcb124e79b4007",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "research/papers/sealed_dephasing.tex": "6d40fb02da074664901bc95724e81a75164218e9424f1e8446d0e87a557cf77c",
        },
        replay_memory_claim,
        requires=("MEMORY",),
    ),
    "L-91c": Review(
        "8239e939f4a631e50f0978a0a603ba87e2b331c12b0bc32b2839fee623ddb36e",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "monograph/checks/lean/README.md": "67ee11e47d531766a5bc7cf13c4e7853c8e658b0f05d1567e7ce793fd1e655c4",
            "monograph/checks/ch21_dephasing_share.v": "e3bb1fd8c3f54088455aecc7fbddbb1a1d63a8066ee402fdff34df15519bd383",
            "monograph/checks/ch21_dephasing.py": "417a9050c52a648b9b50cb00f2a383e696e54ac132d9bfb27197d6ce073bf477",
            "research/frame/Entries.lean": "eeb6ff23e26b13b22ba812ce10f5b089ee00b4bad6db884323b2a457b5d02267",
            "research/frame/check_entries.py": "341d9136f21abd65b6e3ede6d1fdc4be9bf9224b086008e96e63d91a3894ce5e",
            "research/frame/check_memory.py": "62ada1af5ec9988cdeb158afd5b59ea7c99a4c540de02cfc8f27336e64989af5",
            "tests/test_entries.py": "30e5be86f0c61cf73de089e47c71fd3ac0e89d40418bf0d4da42756728987568",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/test_book_checks.py": "ed61302d8d5a424ae1562b11692145e70261eca7f8b1ff5f75920af26b5c0530",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
        },
        replay_entries,
    ),
    PAPER_SITE: Review(
        "c99c22ed5bd4760e0bd03bff7c21bf76017d164f231bce3d57b4222c9ac16fb4",
        SEALED_PAPER,
        replay_paper_site,
    ),
    PAPER_CLOCK: Review(
        "1e5aec6a3fe7d7ee65398f03445d908ad73bc3afe5122998d48c7709d717f76c",
        SEALED_PAPER,
        replay_paper_clock,
        requires=(PAPER_SITE, "L-91b"),
    ),
    SPEC_MEMORY: Review(
        "8ce889d58f57c6555188cce925ce90051f5bd5c48da82c06c8508c16094d5db7",
        PRINTED_MEMORY, replay_spec_memory,
        requires=("L-91b", PAPER_CLOCK),
    ),
    SPEC_SERVICE: Review(
        "1918bf2a98ceca6d7b72f0bd5985caa0b114134eaf153e23b9e4ce50aea0a81c",
        PRINTED_MEMORY, replay_spec_service,
        requires=(SPEC_MEMORY, "MEMORY", "APPOINTMENT"),
    ),
    "WIDTH": Review(
        "1c9fff76c27abbe32366773f09132cc16ed12f816b872fbc4fa12139fb33e960",
        WIDTH_EVIDENCE,
        replay_width,
        requires=("REFILL", "SYNTHESIS"),
    ),
    "L-91d": Review(
        "f37ca5a2c4d5e8921594ebce544724d31084c4e4bccf953f2d3492af51cdffb3",
        {
            **LIFETIME_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/test_card_record.py": "9504a04ba76e4b4418f151f289b8de1078d0fe4637f116dc36a443637e038162",
            "tests/test_alarm_schedule.py": "b9fb82342da0d0f02962490540d69b483d1302a544b4a38fd069f4765f2c28d3",
        },
        partial(replay_comparison_claim, key="L-91d",
                cases=("tests/test_phase_orbits.py",
                       "tests/test_phase_lifetime.py",
                       "tests/test_card_record.py",
                       "tests/test_alarm_schedule.py")),
        requires=("PHASE-GENERAL", "PHASE-ORBITS", "SYNTHESIS"),
    ),
    "L-91e": Review(
        "8f41dde175710a8efad52c1bde40933e41b04025a4ed108ffaadfb6b7a02a80e",
        {
            **REFILL_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="L-91e",
                cases=("tests/test_phase_refill.py",
                       "tests/test_phase_lifetime.py")),
        requires=("REFILL", "L-91d"),
    ),
    "L-91f": Review(
        "d09c35d3f1f552ef6888cc8cbb2558a587aeed292e5fca0bed8b1f14e7ab601c",
        {
            **WIDTH_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="L-91f",
                cases=("tests/test_phase_width.py",
                       "tests/test_phase_refill.py",
                       "tests/test_alarm_schedule.py")),
        requires=("WIDTH", "L-91d"),
    ),
    "MASKS": Review(
        "7aef10d66bc3e0584a172d849ee6f2776981166832c6fd35ff23682397f954b8",
        MASKS_EVIDENCE,
        partial(replay_comparison, key="MASKS", script="masks",
                cases=("tests/test_mask_budget.py",)),
        requires=("WIDTH",),
    ),
    "L-91g": Review(
        "15c737afb2a2830f954acd7dcd257887ee26f10ebf9a5bb923c483181e4927b4",
        {
            **MASKS_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="L-91g",
                cases=("tests/test_mask_budget.py",)),
        requires=("MASKS", "L-91f"),
    ),
    "CARD-PAIR": Review(
        "355179eb51230018d8734e76699dd33580138cdbf0b17d8b07601a80f6a5d179",
        CARD_PAIR_EVIDENCE,
        partial(replay_comparison, key="CARD-PAIR", script="card_to_pair",
                cases=("tests/test_card_to_pair.py", "tests/test_mask_budget.py",)),
        requires=("MASKS",),
    ),
    "L-91h": Review(
        "702cf3b407f06d2cf80999c61afd8b09e23bb5f88a0c0f39b58a310afe23cd61",
        {
            **CARD_PAIR_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="L-91h",
                cases=("tests/test_card_to_pair.py", "tests/test_mask_budget.py",)),
        requires=("CARD-PAIR", "L-91g",),
    ),
    "DURATION": Review(
        "b73d49cfcf22643130656c916ae7b91457690f60e298acb5adc18cac2e685a05",
        DURATION_EVIDENCE,
        partial(replay_comparison, key="DURATION", script="duration",
                cases=("tests/test_duration.py", "tests/test_card_to_pair.py", "tests/test_mask_budget.py",)),
        requires=("CARD-PAIR",),
    ),
    "L-91i": Review(
        "dc7ef0c9ec2a82c60db9953b558f54c20ca19cdbb80337c7bbcd6dd9c0d33686",
        {
            **DURATION_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="L-91i",
                cases=("tests/test_duration.py", "tests/test_card_to_pair.py", "tests/test_mask_budget.py",)),
        requires=("DURATION", "L-91h",),
    ),
    # DURATION runs the combined Lean checker, including TwoSides and OddClock.
    # Check the independent history prices and the proof map after that replay.
    "ODD-CLOCK": Review(
        "76afe300c8b6f818c016437b53f8ca84a5a0a14a75b66a6a1dfa9bdd6117f2aa",
        {
            **DURATION_EVIDENCE,
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
        },
        partial(replay_comparison_claim, key="ODD-CLOCK", cases=("tests/test_duration.py",)),
        requires=("DURATION", "L-91i"),
    ),
    "L-91j": Review(
        "937920f524fe3af593ea7aa8d3492ab0130ce6e1c6e1b5bcc8ee715d6a181f09",
        {
            **LIFETIME_EVIDENCE,
            "monograph/six_returns.tex": "cee74335477ef1018e2791f8fcbee7b6538961b509cd912f3e375498c155ea32",
            "research/frame/ReturnTest.lean": "b2f280ad793b4b3562ed93a1b460c9544b1004707e5d7385fe4c4bd7d19088c8",
            "tests/test_book_ledger.py": "491d1d6dc8f10901976ea32e8388111cd4caf35bc604fe46048d2e194b8bf79c",
            "tests/test_six_returns.py": "0c771070c12e81bdfb2fa3735adb526c83aff878cbfa420cb09db986dd05cb4e",
        },
        replay_pure_returns,
        requires=("L-91d",),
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
    POWER: Review(
        "a26c4b9e58a2c38c74c3196056cbc0b8f3144d1602aafee3648c9a30ebe1e168",
        TAPE_EVIDENCE,
        replay_power,
    ),
    TRIALS: Review(
        "fdd9b919b37c26095052fe23b0c56223137caf99c3bf5bceb364d84e53e654bd",
        TAPE_EVIDENCE,
        replay_trials,
        requires=(POWER,),
    ),
    "L-117j": Review(
        "e7414e49bcd9b68d97cb7e5f1aecc98612419a4e3d8a2a960bf7d6c227f445d2",
        TAPE_EVIDENCE,
        replay_clerk,
        requires=(TRIALS,),
    ),
    "L-117k": Review(
        "69e2d24a21ae3185efa23aaffb8b05583f5933172307433f3975a5cd19045c50",
        TAPE_EVIDENCE,
        replay_automatic,
        requires=(POWER,),
    ),
    "TAPES": Review(
        "812dee7ac9bcbff1caa4f8a2cba0d6c76c9baaca0fc2dcd96f9988820eed6d7a",
        TAPE_EVIDENCE,
        replay_tapes,
        requires=("L-110f", "L-110g", "L-110h", "L-117a", "L-117b", "L-117c", "L-117d",
                  "L-117e", "L-117f", "L-117g", "L-117h", "L-117i", "L-117j", "L-117k"),
    ),
    GUARDS: Review(
        "5f5acb6de8511d8440395da5f540394c8537ee02e608b73f06f9dd228edfcd57",
        GUARD_EVIDENCE,
        replay_guards,
    ),
    "X:thiele_machine_math_spec:spec:fresh-editions": Review(
        "799fc4d6d4142520a217e7b0c10252609a641236e619b5ccd226a9f96becafda",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="X:thiele_machine_math_spec:spec:fresh-editions", test="every_start_and_fresh_label"),
        requires=(GUARDS,),
    ),
    "L-54": Review(
        "ccfa8f817a2737300ac621bdf20da6e7d1b41b774c9fdbbe6f6215af6599a877",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="L-54", test="every_start_and_fresh_label"),
        requires=("X:thiele_machine_math_spec:spec:fresh-editions",),
    ),
    "X:thiele_machine_math_spec:spec:wrap": Review(
        "d991d5116ed49d9ed6a8871b68deae83a4daf96a7ee965e0c3f7767e797aaa71",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="X:thiele_machine_math_spec:spec:wrap", test="wrap_and_toggle"),
        requires=(GUARDS,),
    ),
    "L-55": Review(
        "db5147b9f39edf5a6d6a3ec9a7ecfcb604b36505088ca53bdfa6374cc176d2da",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="L-55", test="wrap_and_toggle"),
        requires=("X:thiele_machine_math_spec:spec:wrap",),
    ),
    "L-56": Review(
        "1eea7900e05bdf7402d7b46cf98af8feef5344e11036f098df35d650d4a3075f",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="L-56", test="rounds_with_arbitrary_hidden_choices"),
        requires=(GUARDS,),
    ),
    "X:thiele_machine_math_spec:spec:value-room": Review(
        "bfcd55eda919a071646cfe674817a58aa10de80d4cb89ce0280746254874c918",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="X:thiele_machine_math_spec:spec:value-room", test="one_bit_per_passing_value"),
        requires=(GUARDS,),
    ),
    "L-57": Review(
        "d28476adfff2f4aac5a947b75e754797569ab1688ba1ff1c0ff59e9c1f4d4135",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="L-57", test="one_bit_per_passing_value"),
        requires=("X:thiele_machine_math_spec:spec:value-room",),
    ),
    "X:thiele_machine_math_spec:spec:toggle-merges": Review(
        "1d8aa02eede4ef6204639053fd1b1edfbfba8562856fd34737405f1f62ba07c5",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="X:thiele_machine_math_spec:spec:toggle-merges", test="wrap_and_toggle"),
        requires=(GUARDS,),
    ),
    "L-58": Review(
        "f1d7bd9f6ea935d3692f06616b55a33243bc206dd714a07e9758bd9a06d89583",
        GUARD_EVIDENCE,
        partial(replay_guard_case, key="L-58", test="wrap_and_toggle"),
        requires=("X:thiele_machine_math_spec:spec:toggle-merges",),
    ),
    HISTORY: Review(
        "c42d2ea2bc11c1de21a48e86946c883d4ded541a090c11583e7061ffc2b1da32",
        HISTORY_EVIDENCE,
        replay_history,
    ),
    "L-31": Review(
        "e9c67b59f224bacd7ba8319b18f2886b971895ca33df53358c42dd84ec2cc991",
        HISTORY_EVIDENCE,
        partial(replay_history_claim, key="L-31"),
        requires=(HISTORY,),
    ),
    EDITIONS: Review(
        "346784060d95ebb3508f169a65b494eed467a2b354bb1a9e5d3d5aaa2574922f",
        HISTORY_EVIDENCE,
        replay_editions,
        requires=(HISTORY,),
    ),
    "L-32": Review(
        "9a98b75eef28ca3b00bf02b531dd7f2f7a2f7acb8e64c0d97862967ce2bf12bd",
        HISTORY_EVIDENCE,
        partial(replay_history_claim, key="L-32"),
        requires=(EDITIONS,),
    ),
    BARE_TOLL: Review(
        "641fe2129a9c4706469d6614c0bff8334adb75d2120074bed47a5547e53a6d9c",
        HANDOFF_EVIDENCE,
        replay_bare_toll,
    ),
    "L-63e": Review(
        "f39f0fe29b70e5ab97475e6c96ed38b952ce7bf6e7f2c212c92a5067a949e471",
        HANDOFF_EVIDENCE,
        partial(replay_handoff, key="L-63e"),
        requires=(BARE_TOLL,),
    ),
    "L-63f": Review(
        "00590d6515eaaac7aefb7b89ce014b119f0641907cccfd079a2e0c5885df903d",
        HANDOFF_EVIDENCE,
        partial(replay_handoff, key="L-63f"),
        requires=(BARE_TOLL,),
    ),
    "CHECKS": Review(
        "dcb3820537bf2a1616cfe190a5e41dd3cef2b5efbd68dd13a2b74d3a9a532503",
        HANDOFF_EVIDENCE,
        partial(replay_handoff, key="CHECKS"),
        requires=(BARE_TOLL, "L-31", "L-32", "L-54", "L-55", "L-56", "L-57", "L-58", "L-63e", "L-63f"),
    ),
    "SET-A": Review(
        "3e2b413bcdbb879fcd70643cae07bc7984b979c72b8587c1d855ecd84c846b01",
        SINK_EVIDENCE,
        replay_sink,
        requires=("REPLAY",),
    ),
    "SET-B": Review(
        "cf3bf921620ec5c85a7711f9e15c53cf354129b891a71177f936e09304378d34",
        SINK_EVIDENCE,
        replay_return_cost,
        requires=("SET-A",),
    ),
    "L-T14": Review(
        "9a40ba0a812457bce4766ec2f0807d10d52ac091b1a8941c0da57cdf328b42e3",
        PACE_EVIDENCE,
        replay_reach_prices,
        requires=("REPLAY",),
    ),
    "L-T18": Review(
        "02276b5fb493b93d83c5f593a5b6973b07dbb21114e26d37acaa471f1ca0d980",
        PACE_EVIDENCE,
        replay_clean_prices,
        requires=("L-T14",),
    ),
    "SET-C": Review(
        "10622f829599616258245e5dd63b5696707dfb56e9febeb8d843e216a3949698",
        PACE_EVIDENCE,
        replay_strip_pace,
        requires=("L-T14", "L-T18", "SET-B"),
    ),
    "SET-D": Review(
        "a7f6c846a7aa791d5deffea05eea84c63699d2ee0dffe2cf01e3a44b6060f6b3",
        PACE_EVIDENCE,
        replay_input_cost,
        requires=("SET-A", "SET-C"),
    ),
    "SET-E": Review(
        "1c459eaefa4ef613daaa7fd7dee066590fc0917ca103cb73bbfbabba237ed253",
        PACE_EVIDENCE,
        replay_three_offers,
        requires=("SET-A", "SET-B", "L-T14", "L-T18", "REPLAY"),
    ),
    "T26-FULL": Review(
        "0685183f507770ae9e71d49ef78880bc4797c825f994f599e17546fce2550d3a",
        TREE_EVIDENCE,
        replay_both_jumps,
        requires=("REPLAY",),
    ),
    "L-T26": Review(
        "ec1c043c74356a55b920c76a486d6a9cde81f85b11eb48bce331f31af8dd8dbb",
        TREE_EVIDENCE,
        replay_tree_prices,
        requires=("T26-FULL",),
    ),
    "X:thiele_machine_math_spec:spec:last-penny": Review(
        "2e8705ba4393e8f3caa0b47c41f12189c5cbe0ca95c53b636ef82805076d1a01",
        TREE_EVIDENCE,
        replay_last_penny,
        requires=("T26-FULL", "L-T26"),
    ),
    CENSUS: Review(
        "f6ab6e79628c3d93ceb147db0924f9af023f1a84f2c3b2d40950a640e0a8d06e",
        {
            **TREE_EVIDENCE,
            "research/uncomputation/tree_marks/Census.v": "f275f30a5ff4b0b742b04f83dfe9c61c614b94118f3166e7170cab1b8ffc847b",
            "research/uncomputation/tree_marks/orbits.hpp": "272893f919da1cc177c9f8a1839fb8f7c3a93e0b418113368e3dabee6b4cdf60",
            "research/uncomputation/tree_marks/census.cpp": "c35f68052fa8eb0390d0aa0fb969a6ef6b265a54b370c479aebbcfd9e4dcb708",
            "research/uncomputation/tree_marks/census.md": "07dca778f2fe2e7fbc06d3f09706f63aa1285cea22bc5ff7ef140c22ca84c722",
            "research/uncomputation/tree_marks/census.txt": "2c0e6d9838415d97af24d66ef40c5071c1cf9d50bd70bff33cb74d1af2ea064b",
            "tests/test_mark_census.py": "f6613bf331fdc808f5837500954157a5f6c9a7210721ce0a1df7d4fa4621a4c0",
        },
        replay_census,
        requires=("T26-FULL", "L-T26", "X:thiele_machine_math_spec:spec:last-penny"),
    ),
    "MARK-CLOCK": Review(
        "1882df8aa02fbf42fbfbedc13b40f11ba47f94b9597a7863f6eef8fab0e4ba1e",
        {
            **TREE_EVIDENCE,
            **marked_tables(),
            "research/uncomputation/tree_marks/orbits.hpp": "272893f919da1cc177c9f8a1839fb8f7c3a93e0b418113368e3dabee6b4cdf60",
            "research/uncomputation/tree_marks/README.md": "206d578964341d7ca188881a72444565ee10358285b7248039115b48eb117ed9",
            "research/uncomputation/tree_marks/clocks.cpp": "0235f0607b2aa4e690146cb7654d5c1cd6f35f20be3dce1d90a7aaf3229b6ea5",
            "research/uncomputation/tree_marks/clocks.md": "161956efc9ff56b4755fee49288f1b5ad401a160dd2a9587fe0f0e0de64e08e5",
            "research/uncomputation/tree_marks/ShortFoot.v": "7caaa98f2fff2866ff655ce31effe191c7dbff3b41f6184b17d5567f7354a019",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "research/uncomputation/tree_marks/check_clocks.py": "102fc669bc5010c270b5842b1423df5d218ab14db4dbaecd3a07e5aa28c8c09a",
            "research/uncomputation/tree_marks/blocks.py": "ff0786739e74726c51c305c450d71cb325d60fb0d41fe66bdfb011f6d3cea2ce",
            "research/uncomputation/tree_marks/testcrossed.py": "19c3f8c12fd981eb223474250298de1d64742c3a4cb1bdd09996ff7ec349590f",
            "research/uncomputation/tree_marks/testreach.py": "775aa5b8807adc7c922e4347bc75fcdcdd2009215ce74a33b7d0c540da1e5493",
            "research/uncomputation/tree_marks/test1.py": "64c42aa4420a7f9e5df9a9076073cdb7cd90142e2ab3032b620075e281263de4",
            "research/uncomputation/tree_marks/h5large.py": "c6d962320693535bbb66b0f576c4498250ab536feeca5bb78b383d5c81fbbb65",
            "research/uncomputation/tree_marks/psi.py": "4bc3fc958dc42c309a4157c2cfe1d5e98d1b270b79baa0805814d9de346e3889",
            "research/uncomputation/tree_marks/psi_vs_exact.txt": "f653cc3fc7beea0d45db175c19622ebdd4dd4a2f34f9f27ac38d0bba41466c7c",
            "research/uncomputation/tree_marks/h5_large_S_certified.txt": "195cc77949f12f70ac72f9a2158b31e7e22cbe48c67d5b5566270d7f7d388399",
            "research/uncomputation/tree_marks/raw.sha256": "960174966f87d566b442899eaa8c37913d76a9339620da60304aa21c6c2202b7",
            "research/uncomputation/tree_marks/frontier.py": "e51283b6229ffeb34753999b88606f99f6e81118cb7d9f0b0c999e6e1ec1cfde",
            "research/uncomputation/tree_marks/frontiers.txt": "4353fdde2e2316ac5df5fdc2a1bdcd938bd1238ed1405ace6874512c81c139ff",
            "research/uncomputation/tree_marks/load.py": "ae19f6853000d8a815697d8b160e24d4bb287910095fcd7037a57b1b58ba21d1",
            "research/uncomputation/tree_marks/pm4.cpp": "d51cdaf41e29ee2749db5a2d0c0f476386f13d8128398055075ab4d919e389c8",
            "research/uncomputation/tree_marks/pmM.cpp": "42099f33a1bacd9286d8f36af4fc674f72d6e8b78d69bebca39c99cbd708578d",
            "research/uncomputation/tree_marks/turns.md": "a4ffb29e0be27aec818293da34ee5d22cd322e64bde1bed0fb48f95dc2a91e8c",
            "research/uncomputation/tree_marks/JoinVisit.v": "e3ea713e0ef7d42937aba54606b08401187bc6f9e9ede550e7c908f8af594fde",
            "research/uncomputation/tree_marks/Visit10.v": "ebf4174b7f25d6d08a21b8040eee72ade2aa5d03987428e6a44e38df4b87f9f8",
            "research/uncomputation/tree_marks/testreach2.py": "015d4a5c64f7c426954b853ad322715f76aa2c6c19ff8add4ba5e3bacf7a0055",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "tests/test_mark_turns.py": "3fbb8b22c261fa4f3616b6a84857549f1510a4b369358640bc72ebf6598d4a73",
            "tests/test_mark_clocks.py": "49ddff9feb86f1168c47a78b8fcc0096adb01b32202a06bd1840e40a2ffb4546",
        },
        replay_mark_clocks,
        requires=(CENSUS,),
    ),
    "MARK-DATA": Review(
        "58c09de66270ac7e0bffc16a768d27efc75a99c31e3bfebf1c304a1e152fc20b",
        {
            **TREE_EVIDENCE,
            **marked_tables(),
            "research/uncomputation/tree_marks/README.md": "206d578964341d7ca188881a72444565ee10358285b7248039115b48eb117ed9",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "research/uncomputation/tree_marks/Gap.v": "50e13c5e1a4dbd7cbbf7706bbab2b4c513d1bdd23a5ac33f733dcfd086dddf43",
            "research/uncomputation/tree_marks/Once.v": "2b160e17e4a1069359fe74292740c358ad53bec1cfaf67c7582196cf80fae60d",
            "research/uncomputation/tree_marks/Splice.v": "04150e06b63a9db3e6b4f1f9d669442d610af104d82090b2ad8f2998471b70ab",
            "research/uncomputation/tree_marks/Zones.v": "7c78e6d0cd9347f4f58d55bf28553ea97be9cc60ec04222c132faadbbdd6ea91",
            "research/uncomputation/tree_marks/ZoneCheck.v": "efea5e7453784c51e3941ed4f03f61611e90a7645c796195f230f0071d192fb9",
            "research/uncomputation/tree_marks/gaps.md": "787d46a37b1cb40eedc84640ec34f1262f48cf6e36e56f992eb008ebbe160a6c",
            "research/uncomputation/tree_marks/load.py": "ae19f6853000d8a815697d8b160e24d4bb287910095fcd7037a57b1b58ba21d1",
            "research/uncomputation/tree_marks/psi.py": "4bc3fc958dc42c309a4157c2cfe1d5e98d1b270b79baa0805814d9de346e3889",
            "research/uncomputation/tree_marks/zone_cases.py": "cb3fb37c9ce4b6c1081dea66d721f239178d85659ebc27419b52dbe596aad2b8",
            "research/uncomputation/tree_marks/raw.sha256": "960174966f87d566b442899eaa8c37913d76a9339620da60304aa21c6c2202b7",
            "research/uncomputation/tree_marks/h5_large_S_certified.txt": "195cc77949f12f70ac72f9a2158b31e7e22cbe48c67d5b5566270d7f7d388399",
            "tests/test_mark_gaps.py": "2eb61862c4f5cecb59adbb54a39ccbe5167f6cd8c2c69b9bd52f7dd01eedef39",
            "research/uncomputation/tree_clock_tools/checked/Fill.v": "a10f2d4dbb509673254bdfd422e15b3ac7c9917136f363e5b0c95d8620709fc6",
        },
        replay_mark_data,
        requires=("MARK-CLOCK",),
    ),
    "MARK-GROWTH": Review(
        "0a734ff714a6b405db9945d4bcc58cb3d6b0d8c7d6a8f4b0d5da23c2a8d0d757",
        {
            **TREE_EVIDENCE,
            **marked_tables(),
            "research/uncomputation/tree_marks/README.md": "206d578964341d7ca188881a72444565ee10358285b7248039115b48eb117ed9",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "research/uncomputation/tree_marks/Gap.v": "50e13c5e1a4dbd7cbbf7706bbab2b4c513d1bdd23a5ac33f733dcfd086dddf43",
            "research/uncomputation/tree_marks/Splice.v": "04150e06b63a9db3e6b4f1f9d669442d610af104d82090b2ad8f2998471b70ab",
            "research/uncomputation/tree_marks/Zones.v": "7c78e6d0cd9347f4f58d55bf28553ea97be9cc60ec04222c132faadbbdd6ea91",
            "research/uncomputation/tree_marks/Speed.v": "7daad8ab212f978aadcdc5c8ba0ce6fe0916bf7b84d43a149e00390300c0f7be",
            "research/uncomputation/tree_marks/Earlier.v": "4cbf3163aabc85e23f9358c9547298adb3429e4d00ddeb944e9b5586cbe7257c",
            "research/uncomputation/tree_marks/speed.md": "d23f58cd1424c88b30c5bb207c17a9b7f6b25b048591530ac28c70dacbe994a4",
            "research/uncomputation/tree_marks/fastest.py": "5336d80c237d126b1b0787778557f66f0b11771aca72f139dd0c475959bb7f14",
            "research/uncomputation/tree_marks/CutPrice.v": "530e253a79ffa20d7d05ff5e204cdde2f234450022ac275a7e69d88d1974eab1",
            "research/uncomputation/tree_marks/cut_price.py": "ea0a50bd81b10c4463ece31f75be678d911ddbb6b7ac0f90b01aa61f169bd41b",
            "research/uncomputation/tree_marks/cut_price.md": "eef165bb3823e68ed4c5dbf0ef2ac6983e6e15092dc54b4199c7be3ed9547adb",
            "monograph/tree_pace.tex": "2dd38398af641da1854cf84c7df149c5cbde7060b29f3073ea99cb5783f08f37",
            "research/uncomputation/tree_marks/raw.sha256": "960174966f87d566b442899eaa8c37913d76a9339620da60304aa21c6c2202b7",
            "research/uncomputation/tree_marks/load.py": "ae19f6853000d8a815697d8b160e24d4bb287910095fcd7037a57b1b58ba21d1",
            "tests/test_fastest_clean.py": "238152b98fab99545146617eae087a208061feb6ff38477b2004edfda4bf265e",
        },
        replay_mark_growth,
        requires=("MARK-DATA",),
    ),
    "MARK-SPLIT": Review(
        "32e0aa5a30ce5f95f29e2287fce7cddf78f3e0e18a5c365fb98f51521ed7ccb3",
        {
            **TREE_EVIDENCE,
            "monograph/greedy_cuts.tex": "db7470915382adb38c1aa44578159ea24405aabd960e7a9eadc3ad62c49807fa",
            "monograph/tree_pace.tex": "2dd38398af641da1854cf84c7df149c5cbde7060b29f3073ea99cb5783f08f37",
            "tests/test_greedy_cuts.py": "eb20f38d9216c28320687279f2a62b4172a19b68bbd8e22f46d175825ee273f6",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "research/uncomputation/tree_marks/README.md": "206d578964341d7ca188881a72444565ee10358285b7248039115b48eb117ed9",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "research/uncomputation/tree_marks/Earlier.v": "4cbf3163aabc85e23f9358c9547298adb3429e4d00ddeb944e9b5586cbe7257c",
            "research/uncomputation/tree_marks/CutPrice.v": "530e253a79ffa20d7d05ff5e204cdde2f234450022ac275a7e69d88d1974eab1",
            "research/uncomputation/tree_marks/cut_price.py": "ea0a50bd81b10c4463ece31f75be678d911ddbb6b7ac0f90b01aa61f169bd41b",
            "research/uncomputation/tree_marks/cut_price.md": "eef165bb3823e68ed4c5dbf0ef2ac6983e6e15092dc54b4199c7be3ed9547adb",
            "research/uncomputation/tree_marks/Greedy.v": "44062667b4d845490af0c378caea323bb0b9793e016ac112972c3f69493f609a",
            "research/uncomputation/tree_marks/greedy.py": "2018376ce88aa3225a8f1fc7786ca8095e0e93b8cc799f188a4674e31b9190d6",
        },
        replay_mark_split,
        requires=("MARK-GROWTH",),
    ),
    "MARK-WIDE": Review(
        "1c4d4160c2fbda40a26088c2db9df68e56618ea42ccb4d2c50cd251d60861453",
        {
            **TREE_EVIDENCE,
            "monograph/mark_savings.tex": "7cd9784f4e6a011aff7a55c3979f204f878f73fe00f8651ebc2f172b0502a9f1",
            "tests/test_mark_savings.py": "ddcc9f882986abbe8001174ff5f94eeb7ef30c3cb70fe8aa0cc77aea4269b8ff",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "research/uncomputation/tree_marks/Gap.v": "50e13c5e1a4dbd7cbbf7706bbab2b4c513d1bdd23a5ac33f733dcfd086dddf43",
            "research/uncomputation/tree_marks/Zones.v": "7c78e6d0cd9347f4f58d55bf28553ea97be9cc60ec04222c132faadbbdd6ea91",
            "research/uncomputation/tree_marks/Edge.v": "2e78b7b227e0a68fb2cd121de12de610df85079f5bc3f9384474426f7071230d",
            "research/uncomputation/tree_marks/Greedy.v": "44062667b4d845490af0c378caea323bb0b9793e016ac112972c3f69493f609a",
            "research/uncomputation/tree_marks/CutPrice.v": "530e253a79ffa20d7d05ff5e204cdde2f234450022ac275a7e69d88d1974eab1",
            "research/uncomputation/tree_marks/Earlier.v": "4cbf3163aabc85e23f9358c9547298adb3429e4d00ddeb944e9b5586cbe7257c",
            "research/uncomputation/tree_marks/Three.v": "8750adb0fe0d473c3ca55a53702c90acce1ef04e53172d702103ef712e428849",
            "research/uncomputation/tree_marks/three.py": "126d02c0902df4be84a450e8f068ee8eb75b481cdb11703bf7063127d9d1c71e",
            "research/uncomputation/tree_marks/greedy.py": "2018376ce88aa3225a8f1fc7786ca8095e0e93b8cc799f188a4674e31b9190d6",
        },
        replay_mark_wide,
        requires=("MARK-SPLIT",),
    ),
    "RETURN-BASE": Review(
        "04cabb162738df3503022a75fdacc59b4d312813f4c9e4a6abe5b9534f2e0b90",
        TREE_EVIDENCE,
        replay_tree_returns,
        requires=("T26-FULL", "L-T26", "SET-A", "SET-B"),
    ),
    "RETURN-44": Review(
        "c074c1b3af4fa7e283edfe38ee8f1510b2dd3d3817ceb666834808e6ed6e3e25",
        TREE_EVIDENCE,
        replay_return_gap,
        requires=("T26-FULL", "RETURN-BASE"),
    ),
    "RETURN-69": Review(
        "db81ee8e3b7ebc6e83d4eee7b134c6590b5e67c1cde07235704717c471d339d4",
        TREE_EVIDENCE,
        replay_tall_return,
        requires=("T26-FULL", "RETURN-BASE", "RETURN-44"),
    ),
    "TREE-WEAVE": Review(
        "faa6886a7c30d602341ad9b8c7aac17f24d64c8849fdc7468ffb8242def69ae2",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/sharing.tex": "5c3c007f1dad278edcdab228add9e543cbf1e4e155a972d75902aec3eb34a22d",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/NextTwo.v": "9fefd365f707fd57b5b8dc7edbb39436932649b01dc64295a3d2ffb1be9f4218",
            "research/uncomputation/tree_clock_tools/checked/Peaks18.v": "ac20055735340c9451bdf260c8af8051dfb737c46bfd375e9033cf8923170bb5",
            "research/uncomputation/tree_clock_tools/checked/Loan17.v": "4ec32e29eb96d0f3ae1607e477f9ebc770ee6f48c652ee1e621754aa4beca8af",
            "research/uncomputation/tree_clock_tools/reach_h6_s18.txt": "9f29698b5671761510968e0ae353527614a987667246c86d77a05b4690d10466",
            "research/uncomputation/tree_clock_tools/checked/Thirteen.v": "c8d8b53e405992679d32ce4af1e7f3d1fc082d767b0ee264f56b572377bb94a4",
            "research/uncomputation/tree_clock_tools/checked/check.py": "66463df76b26e3107ab6f918e05d3ed49ce1c90399f57a2ebb7029807ded9d94",
            "tests/test_tree_sharing.py": "4626337db15a4b4fb0f43ae03e3d40940052948bbefba868bc58f544aa9ffff0",
        },
        replay_sharing,
        requires=("REPLAY",),
    ),
    "TREE-MERGE": Review(
        "bf9c621f463edbb3863379b21b124377313491166ed76732668a2cae51a5d2b7",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_hills.tex": "a053274a2373654352062ec9625efbe659aa75abb193b21385f6637126cbfb2f",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "tests/test_tree_hills.py": "ac69c3aac1637e96644abcf43dc59e5a700e2ec46d85ce9f94612da0aba213f4",
            "research/uncomputation/tree_clock_tools/liu.py": "f15140378d6a62a7c53598712e39d503d4593b5a0877ad967b0b92b49adc32de",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/Hills.v": "bced1b2b11d1f16f38127eb8958f1221f2888472c22a166d71801ae74bb7aaf4",
            "research/uncomputation/tree_clock_tools/checked/Match.v": "c594fca73e490f0ae5129639b192b8b26db99ec683c148564ae77d0e2d753f05",
            "research/uncomputation/tree_clock_tools/checked/check_hills.py": "23ba55543dc9b031e85bef13c6bd2413511690169ef720c98c7f410987fdd966",
        },
        replay_merge,
        requires=("TREE-WEAVE",),
    ),
    "TREE-CARDS": Review(
        "e8a0d059fd94eff01e7aa6c53d2014ee3ee76dd6d46d32e7d28353dc907d8e50",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_labels.tex": "5946fe3b7cc2a73a580b3a9dc3728e7bec113bc22c21f181586ec91b8122dc53",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree_clock.cpp": "589e8f93eb43bd230470637c045286c0fd25a5eecbbb1e1c917657a0dfe31d31",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Pocket.v": "05c027eaae136ffc6f686ce067d24963221783b5aed5a88d3184832ef2c03f43",
            "research/uncomputation/tree_clock_tools/checked/Small.v": "5c77389bd16d8ae2c14dfa66da1e77e10e0ee5b67d3fb023af38fa17bba3ebe3",
            "research/uncomputation/tree_clock_tools/checked/check_layers.py": "aa2a2f8a68ba983944e029419887a752a45d504d42114bdeab7cc43490aecaf3",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "tests/test_tree_cards.py": "dea7f6b0b2829ce4f54fe9dd492f93544d7a14ddfc11bcdba923ee6dd8c08621",
        },
        replay_cards,
        requires=("REPLAY",),
    ),
    "TREE-RANKS": Review(
        "fab4b92310ac9916889b0775672c6bff5b4278e3d531fa394093a21fcb0e5dc8",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_ranks.tex": "d3635bba3d2dfc55d8a0c21b3d74b148f0e7e012578e1c7495825c5d45daea8c",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "tests/test_tree_ranks.py": "1374234c31711df5062a2e989abd03bcad1c4cc58638d9a5a68d26bc58b657c1",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/Hills.v": "bced1b2b11d1f16f38127eb8958f1221f2888472c22a166d71801ae74bb7aaf4",
            "research/uncomputation/tree_clock_tools/checked/Match.v": "c594fca73e490f0ae5129639b192b8b26db99ec683c148564ae77d0e2d753f05",
            "research/uncomputation/tree_clock_tools/checked/Finish.v": "0c76c5e99a0041a3d70297250cc8d8e5d9590848d1411e5d9c64bfaa780ba2b9",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Ranks.v": "fcc4704160df37a53b5664a23db0ddf0513e3f1781754b5e78c4c8271d8959e1",
            "research/uncomputation/tree_clock_tools/checked/Climb.v": "72cffabded46b7f9fdd51a957745dbb919391785abb4836431d14a8ca517414a",
            "research/uncomputation/tree_clock_tools/checked/Pairs.v": "f27dc30b19d0fea5129c9a7437cae5f92e436c621575e55e7fab8994d3e289f3",
            "research/uncomputation/tree_clock_tools/checked/Rounding.v": "c20cf78d7a4e4aadf1efe366269eaedabbd0d86f853765219af3003d98353e92",
            "research/uncomputation/tree_clock_tools/checked/Shortage.v": "adf8661c96c59848298b7c31241eab2c1ae5b96d513c57bf58f4504b2586f743",
            "research/uncomputation/tree_clock_tools/checked/Twin.v": "498f4db22d94f0c63dde0b345d249aed85fe0a0a2c6db1363f891bb505a9f1bc",
            "research/uncomputation/tree_clock_tools/checked/check_ranks.py": "76ce0651c2fc25b80063ab847c105a20f39d9e1b5c6a31babd551a284bae0be3",
            "research/uncomputation/tree_clock_tools/checked/peak_prices.py": "f6d21909151ddd1bca7555321505fd7445a230608f3dcea4131c67542bedd03e",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
            "research/uncomputation/tree_clock_tools/checked/large_sides.py": "598cbd0fffb9309d3f03474b458c85e191eca72337418c028e19a0fd43ac8f25",
            "research/uncomputation/tree_clock_tools/checked/grid_code.py": "c2c0953accefe64010a0c7b700ca503ac4f10117564b5dcdb13a56cf77a2ef06",
            "research/uncomputation/tree_clock_tools/checked/nine_slots.py": "58c3b7b8b359c55b93a6a444c3b01a71bf604fe515cb64e73dfe5588edd5776c",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/photographs.py": "88299a0e4a8b160d41590a5c8c7f5fd7693d63533f396f2b185d542288c34f8d",
            "research/uncomputation/tree_clock_tools/checked/try_profiles.py": "ab1f675fc5219ee61a415fbf30bd6a74c0be2633a52679d5195845989d1a9890",
        },
        replay_ranks,
        requires=("TREE-MERGE", "TREE-CARDS"),
    ),
    "TREE-BRANCHES": Review(
        "6e10124eb76eea8a0af8558c32916f30a2c1f2a59c4686263ba35c99a45a29a7",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_branches.tex": "e5393931b2f09a4d37287f99c7e28555a50a58ae72b7bec400ff720c4673ec90",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "tests/test_tree_branches.py": "1bcce3034e4d48dfb58fe39baa19483139f0df11766b57e08a481bea124075a0",
            "tests/test_tree_early.py": "12352e77370762729909cdc1aa9c80c2692aa5f88c6665a495595266a61fa60e",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree_clock_tools/liu.py": "f15140378d6a62a7c53598712e39d503d4593b5a0877ad967b0b92b49adc32de",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/Hills.v": "bced1b2b11d1f16f38127eb8958f1221f2888472c22a166d71801ae74bb7aaf4",
            "research/uncomputation/tree_clock_tools/checked/Match.v": "c594fca73e490f0ae5129639b192b8b26db99ec683c148564ae77d0e2d753f05",
            "research/uncomputation/tree_clock_tools/checked/Finish.v": "0c76c5e99a0041a3d70297250cc8d8e5d9590848d1411e5d9c64bfaa780ba2b9",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Early.v": "6751d702c4909984df792f6edcd082259430162ceba85723a5b4159a6d52e6b3",
            "research/uncomputation/tree_clock_tools/checked/Pending.v": "44f12b91e895ff6f3d67def0766a9032a07c7c5c44397987260b125a20106d08",
            "research/uncomputation/tree_clock_tools/checked/Repay.v": "2aec9e2e75d6de64f8cbcd56c1d1f1a435563a66062ba850ad5415af32deafc6",
            "research/uncomputation/tree_clock_tools/checked/Branches.v": "102ea227a60c562e8b5ecf0ab6844f426d34a61b0387e8df1f09b87424349d20",
            "research/uncomputation/tree_clock_tools/checked/check_branches.py": "adda74f521b0e0af719c8912af2fcd9e94e0a16a159722f004bd7ed1d94a7072",
        },
        replay_branches,
        requires=("TREE-MERGE",),
    ),
    "TREE-FILL": Review(
        "1deccc44420f4d2c7d7a0afc945d507d6bf975f59b6ce5c9a012da2f5415e773",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_fill.tex": "e66a3ccac189e6610e6e006f02ce6d592a71c8d58240a27429a164b41e9800f2",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "tests/test_tree_fill.py": "377e0feedfc8d8f3c768c263b61adfa875f6f9ff94b7740a891769f58217e1b2",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Early.v": "6751d702c4909984df792f6edcd082259430162ceba85723a5b4159a6d52e6b3",
            "research/uncomputation/tree_clock_tools/checked/Fill.v": "a10f2d4dbb509673254bdfd422e15b3ac7c9917136f363e5b0c95d8620709fc6",
            "research/uncomputation/tree_clock_tools/checked/CleanFill.v": "38ae33b29f15fb9f0cef74082056a82b7284ed782978eb9e66e4e13d9a1ab03a",
            "research/uncomputation/tree_clock_tools/checked/check_fill.py": "4c8d890647d55673f64a79b460c8f4e3fa623c45133242373da2a3407c82381f",
        },
        replay_fill,
    ),
    "TREE-PHOTO": Review(
        "ac5d5260e91110b49b3d1a320a9122c92b4d04682210af102a85783f4a50a6e6",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_join.tex": "e6716e9713d377f01186cb5259956da2bdbd4a110eadf1d3ce4b635eda85e0ae",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "tests/test_tree_profiles.py": "44df8f330f107c019645f1224ab51a4de159bcaa176830103f9f70d48811a9da",
            "tests/test_tree_photographs.py": "b6ca5034daabd96430d2651b650d127b0dba6184f3da667ea922bd999302607e",
            "research/uncomputation/tree_clock_tools/checked/Album.v": "3a869a5f0bd2559e6f273e6c032f76788032e53405f83d90e45742abce2a888b",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Finish10.v": "1836d858cdde50d198349d562fceedf7a1faae928b06c05a4270c56467daa661",
            "research/uncomputation/tree_clock_tools/checked/Finish11.v": "3e601cec576134a54d10d2eb698464b6a2570c82860f48f38e4a1454b8729295",
            "research/uncomputation/tree_clock_tools/checked/Finish12.v": "b78d331584fec1c52953f873a5d067831992911acef282010e3d5531a2db278c",
            "research/uncomputation/tree_clock_tools/checked/Five.v": "401a8d4d0d910cd34ac93980b59101b72674347bccd927b84fb24a0dbff7e210",
            "research/uncomputation/tree_clock_tools/checked/Join.v": "fa78fd524dd2f60f2400420d38538ae43b0733b467a323f50cafc5d8c9bc388b",
            "research/uncomputation/tree_clock_tools/checked/PhotoRates.v": "e07d7b32bf438b4847793c36c4a66f82e0f76af4751da3d210854b49802422e7",
            "research/uncomputation/tree_clock_tools/checked/Quick.v": "5754f8b2d2f7cc25ec5ea39deb96b2867be6fcf1941dd8397b6e494966317bd0",
            "research/uncomputation/tree_clock_tools/checked/Nine.v": "da692a713e06ef9d71a9eef55b8bb78508e78edf7422f34375d0f62446194129",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Profile.v": "79d46d60cd9cce953c620488cf46e3a9cf47b8c505ec8229b4e273edc3253e22",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/photographs.py": "88299a0e4a8b160d41590a5c8c7f5fd7693d63533f396f2b185d542288c34f8d",
            "research/uncomputation/tree_clock_tools/checked/check_photos.py": "e1671afc2ced1bbe2eefbdf8d677002fe616bbcec5ee1d8e322a1de1c6552e35",
            "research/uncomputation/tree_clock_tools/checked/try_profiles.py": "ab1f675fc5219ee61a415fbf30bd6a74c0be2633a52679d5195845989d1a9890",
            "research/uncomputation/tree_clock_tools/checked/check_layers.py": "aa2a2f8a68ba983944e029419887a752a45d504d42114bdeab7cc43490aecaf3",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/Small.v": "5c77389bd16d8ae2c14dfa66da1e77e10e0ee5b67d3fb023af38fa17bba3ebe3",
            "research/uncomputation/tree_clock_tools/checked/Pocket.v": "05c027eaae136ffc6f686ce067d24963221783b5aed5a88d3184832ef2c03f43",
        },
        replay_photo,
        requires=("REPLAY", "TREE-WEAVE", "TREE-CARDS"),
    ),
    "TREE-NINE": Review(
        "13c7a540acc88878d25a7d4b6be7ad9a02f160e26c6d74e4bce1421c947778ef",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_nine.tex": "3b0a7151aed36e67a930c9b5fefdde0bfed997b26f9b2d5c0bae4d7304a18888",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "tests/test_nine_slots.py": "1f7eadef0b86e6add7c1ac5f50815701bac9f89283554825dd2b885c629698f0",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "research/uncomputation/tree_clock_tools/checked/NoReturn.v": "b1659a378c7752555e97e9157bdcaf35177994bed5f01df14376eff49f3f6142",
            "research/uncomputation/tree_clock_tools/checked/Prices.v": "6a1cbcd4d2c4f92d48ef6bc4cabbeb22895d4e96e4b18b149bb7b4b38fc2715d",
            "research/uncomputation/tree_clock_tools/checked/Six.v": "a5bf3bdac22b93101c9d179dff80adca2ff52a94457f2598d4a212e6509e0c97",
            "research/uncomputation/tree_clock_tools/checked/Visit.v": "a9ecfe26bc66316ce37d6f65fc0ca77181e31cb2f746bc382a78e5b74641f8e0",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/Five.v": "401a8d4d0d910cd34ac93980b59101b72674347bccd927b84fb24a0dbff7e210",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Quick.v": "5754f8b2d2f7cc25ec5ea39deb96b2867be6fcf1941dd8397b6e494966317bd0",
            "research/uncomputation/tree_clock_tools/checked/Join.v": "fa78fd524dd2f60f2400420d38538ae43b0733b467a323f50cafc5d8c9bc388b",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/photographs.py": "88299a0e4a8b160d41590a5c8c7f5fd7693d63533f396f2b185d542288c34f8d",
            "research/uncomputation/tree_clock_tools/checked/try_profiles.py": "ab1f675fc5219ee61a415fbf30bd6a74c0be2633a52679d5195845989d1a9890",
            "research/uncomputation/tree_clock_tools/checked/nine_slots.py": "58c3b7b8b359c55b93a6a444c3b01a71bf604fe515cb64e73dfe5588edd5776c",
            "research/uncomputation/tree_clock_tools/checked/check_six.py": "a704da1ed297c84588801b7f062f38a8bf76db634593d081d500a208c12304ee",
        },
        replay_nine,
        requires=("REPLAY", "TREE-WEAVE", "TREE-CARDS", "TREE-PHOTO"),
    ),
    "TREE-ROUTES": Review(
        "f8f8dbef878caa78b6282022d74a73532326fcaae47cf023288ac4809167b0fc",
        {
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_routes.tex": "b13e89675910693eb8e207f6c83538ab546c4ed897ffd523ddbf0f6ce4568d65",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "tests/test_tree_routes.py": "21876a4fde8e8097dba897b6b39ef92e27ed883a05a4b263c6fd66cfd6ac3b25",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "research/uncomputation/tree_clock_tools/checked/Both.v": "c4448fea7ce56c787950ec41421e7095341423db22d10f4b5cc4637e4ded9cda",
            "research/uncomputation/tree_clock_tools/checked/Eleven.v": "ff1e12b8a428835528fe66618af980c5f3771de3743a6681ae795b93dcc0da63",
            "research/uncomputation/tree_clock_tools/checked/Twelve.v": "c2e2638048208795d7e57e7326044df0639261db0cc7bf8cd0dfffcbb91b1f08",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/Visits.v": "217672e28ad481506c79060544d3bfa85f47fcd62703ced525cca7c8c8939ee7",
            "research/uncomputation/tree_clock_tools/checked/check_routes.py": "57fbb0cacc52c2bd10c1a512924eee4ed761d59779a0ee7e52ce96d278abc3ca",
        },
        replay_tree_routes,
        requires=("REPLAY",),
    ),
    "TREE-TEN": Review(
        "beaf5ffa5e01a724f79f8755d7a55199e0b29ead375975a5bddeaae8cfa62d91",
        {
            **TREE_BRANCHES,
            "monograph/tree_ten.tex": "ced681876bc403a544e16a4c750fff3c6922bb5601cfa349fa33da4b9b4a3483",
            "tests/test_ten_slots.py": "b313aa1675d5d2c2f36f186e9eb04dad7c5818a259a8ff4b4713b10d63529c0e",
            "research/uncomputation/tree_clock_tools/checked/Fork.v": "ec44ab8670b7bc67277a516af177fd535adfbae1faac70703e7ecfb60762b15c",
            "research/uncomputation/tree_clock_tools/checked/Branch10.v": "e30c3d9fe4f822a6fcbfedd871e5387fabccbd9eebddc42d92353f10e9b6db79",
            "research/uncomputation/tree_clock_tools/checked/Ready10.v": "a80152312f3c02135a895fefee4690d315fd2ec76ebf75f1c522f8dc0a59fde4",
            "research/uncomputation/tree_clock_tools/checked/Short10.v": "89eddc8ee0fd6bafd4ce7296e571c520c90d59e2d926a1bb97de3b9ccf639790",
            "research/uncomputation/tree_clock_tools/checked/Bills10.v": "069971c947f8f3381e3e1fbb6e0fc4f30dad1c9d1f5a598c2f6ec3f4592c5f8a",
        },
        replay_tree_ten,
        requires=("REPLAY", "TREE-WEAVE", "TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-ROUTES"),
    ),
    "TREE-ELEVEN": Review(
        "833634a8683247c5154d89c5da6dfb9ff3f1e4682e82a12b76c7603aa9eb4e0a",
        {
            "research/uncomputation/tree_clock_tools/checked/GridCode.v": "95782db4bc4efa9a750d434c1148d0f32675b1ab9dd4cf5f41a273e02bef4299",
            **TREE_BRANCHES,
            "monograph/tree_eleven.tex": "9a6992db90df1e94569ffa8c9d3944ea43bef40a20cd3f33977cec4f260b1bf7",
            "monograph/tree_ranks.tex": "d3635bba3d2dfc55d8a0c21b3d74b148f0e7e012578e1c7495825c5d45daea8c",
            "monograph/tree_ten.tex": "ced681876bc403a544e16a4c750fff3c6922bb5601cfa349fa33da4b9b4a3483",
            "tests/test_wide_tree_cards.py": "85b4e4f640928f367583a700b7d15c5b335693c6b494d9600a8f946cbeaaeadb",
            "tests/test_tree_ranks.py": "1374234c31711df5062a2e989abd03bcad1c4cc58638d9a5a68d26bc58b657c1",
            "research/uncomputation/tree_clock_tools/checked/Fork.v": "ec44ab8670b7bc67277a516af177fd535adfbae1faac70703e7ecfb60762b15c",
            "research/uncomputation/tree_clock_tools/checked/Eleven.v": "ff1e12b8a428835528fe66618af980c5f3771de3743a6681ae795b93dcc0da63",
            "research/uncomputation/tree_clock_tools/checked/Ready11.v": "0534df3366659f378137b5add5233a63a6e0e60ecd93121da2006aac91bd36cf",
            "research/uncomputation/tree_clock_tools/checked/Meet11.v": "b37374f2911b83c4b72b3a3a8b0633605f3d678fb1943f3bf3ce33caf13986e2",
            "research/uncomputation/tree_clock_tools/checked/Time11.v": "824f7387fe5cc094e7cb20b7e2f5f2ee1003ad73ab2ba290ecbbe1e838c98620",
            "research/uncomputation/tree_clock_tools/checked/peak_prices.py": "f6d21909151ddd1bca7555321505fd7445a230608f3dcea4131c67542bedd03e",
            "research/uncomputation/tree_clock_tools/checked/check_eleven.py": "2a17bc4c4fe034d26cb7933ee6e2c084a4ded7d94b5b691659d104ce357c16ae",
        },
        replay_tree_eleven,
        requires=("TREE-TEN", "TREE-RANKS",),
    ),
    "TREE-TWELVE": Review(
        "845245612aa894fe360683a6e13a823b7bd5a50eababad4ff7753a1f30606c40",
        {
            "research/uncomputation/tree_clock_tools/checked/GridCode.v": "95782db4bc4efa9a750d434c1148d0f32675b1ab9dd4cf5f41a273e02bef4299",
            **TREE_BRANCHES,
            "monograph/tree_twelve.tex": "87a78ea0e9661a4844f59e789a63ec6311b5b4e09349e3fe05f2b018d801fa18",
            "monograph/tree_ranks.tex": "d3635bba3d2dfc55d8a0c21b3d74b148f0e7e012578e1c7495825c5d45daea8c",
            "monograph/tree_ten.tex": "ced681876bc403a544e16a4c750fff3c6922bb5601cfa349fa33da4b9b4a3483",
            "tests/test_wide_tree_cards.py": "85b4e4f640928f367583a700b7d15c5b335693c6b494d9600a8f946cbeaaeadb",
            "tests/test_tree_ranks.py": "1374234c31711df5062a2e989abd03bcad1c4cc58638d9a5a68d26bc58b657c1",
            "research/uncomputation/tree_clock_tools/checked/Fork.v": "ec44ab8670b7bc67277a516af177fd535adfbae1faac70703e7ecfb60762b15c",
            "research/uncomputation/tree_clock_tools/checked/Twelve.v": "c2e2638048208795d7e57e7326044df0639261db0cc7bf8cd0dfffcbb91b1f08",
            "research/uncomputation/tree_clock_tools/checked/ReadySplit12.v": "72aa0a268bd2c65ce99e51ff010c6c66ba1ea2f20a7c5cac415c2e8cd09d66a5",
            "research/uncomputation/tree_clock_tools/checked/Compact12.v": "c3851116e17ffc29430dd74d2479c1b9228de53206c0fdb8b5a202218cf2ddbf",
            "research/uncomputation/tree_clock_tools/checked/Final12.v": "ef9fccfb539601cf367fd6fa886a0682597306f2bad0c07c46294ca3d76ca333",
            "research/uncomputation/tree_clock_tools/checked/check_twelve.py": "697e2b0b50894c2d0979d25894c94e970c385a77b3f132408b2e6e131a61cbbb",
            "research/uncomputation/tree_clock_tools/checked/twelve_slots.py": "1ee8bebf60f88341ccfe30f2cf455ab2e48328c8c91903e997ae537cb7c3ba22",
            "research/uncomputation/tree_clock_tools/checked/peak_prices.py": "f6d21909151ddd1bca7555321505fd7445a230608f3dcea4131c67542bedd03e",
        },
        replay_tree_twelve,
        requires=("TREE-TEN", "TREE-RANKS"),
    ),
    "TREE-PRUNE": Review(
        "be2110319fe072d46b93e3b7040bed160fea5f52e399fef3f25557a329a7dd73",
        {
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/check_tall.py": "74b16d4ee0475fe40a6302d63a68ccf92b46f22d319565efb889fd6a4885e425",
            "research/uncomputation/tree_clock_tools/checked/Tall.v": "f732ac8004ece25069339f3ac6ea7372c3340c588eb6b3a6422f95a8baeb1f35",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_prune.tex": "9875c4835651590aac9b338544b1a43272803ebb45e93c86f6bef3f70bfc1f0b",
            "monograph/tree_fill.tex": "e66a3ccac189e6610e6e006f02ce6d592a71c8d58240a27429a164b41e9800f2",
            "monograph/tree_branches.tex": "e5393931b2f09a4d37287f99c7e28555a50a58ae72b7bec400ff720c4673ec90",
            "tests/test_threshold_reports.py": "dd128ac84e99ae3361e90aae830f611ac2a54fd420db05f56b1f2e228ac0b43f",
            "research/uncomputation/tree_clock_tools/thresholds/reports.cpp": "4d1d77eff4bb1e6e085c2e8c89d6420d4b2755489919240072e7f6083cc60e07",
            "research/uncomputation/tree_clock_tools/thr4.py": "afd243806295b9e978436a8d940f28660992478a94a1e48074f9635e6b890dc9",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/Hills.v": "bced1b2b11d1f16f38127eb8958f1221f2888472c22a166d71801ae74bb7aaf4",
            "research/uncomputation/tree_clock_tools/checked/Match.v": "c594fca73e490f0ae5129639b192b8b26db99ec683c148564ae77d0e2d753f05",
            "research/uncomputation/tree_clock_tools/checked/Finish.v": "0c76c5e99a0041a3d70297250cc8d8e5d9590848d1411e5d9c64bfaa780ba2b9",
            "research/uncomputation/tree_clock_tools/checked/Prune.v": "1309c532697160919f7d7cbe15ce6b31b8a4efd8860919dad5eadfa119f41ac5",
            "research/uncomputation/tree_clock_tools/checked/check_prune.py": "629e25c65e12db569fd5b6d5e0a6ff8b09e5f2839a68ac1419d422b6aed569a1",
        },
        replay_tree_prune,
        requires=("TREE-BRANCHES", "TREE-FILL",),
    ),
    "TREE-PLAN": Review(
        "5b0fe7a8066baa4161558de6dd8358099bacad2c24dab1465ab33976c754b092",
        PLAN_INPUTS,
        replay_tree_plan,
        requires=("TREE-PRUNE", "TREE-FILL"),
    ),
    PAPER_THRESHOLDS: Review(
        "6a6ca1ece02cc7e56d4bea7ccba863379b125f928da3b04a032d602a63764bbb",
        {
            **PLAN_INPUTS,
            "research/uncomputation/tree_clock_tools/checked/Fast8.v": "6996a84bef19c98e7db9f98f46ede06fb65d75731f86f37e8c806544399d7d7f",
            "research/uncomputation/tree_clock_tools/checked/Fast9.v": "e9f0c093c7d24a01e496c6634f962c09e471023aa142eeec8e74eb9dc712d36e",
            "research/uncomputation/tree_clock_tools/checked/Printed.v": "00fa2386050fd902647f616bc92c792b55a8b1e99961379fd23d29870fc316ec",
            "research/uncomputation/tree_clock_tools/checked/NoSlack.v": "2bd0cd03c3c020034e6db607005b4e508d73c345669c87e5e1c97e81a5115b44",
            "research/uncomputation/tree_clock_tools/slot_bound.md": "d528a857ec822251c4b6bff678111b8dbdb60b9af7be542c110b8a2d96de3391",
            "tests/test_one_peak.py": "e71ba47a6b2dcc4c6ec2c1ea632f2fd97b2f12f994dd4558e3f72d4251824821",
            "tests/test_paper_tables.py": "5a4d6abcf2b553fe2a13a39ee4183bc0b5ae20ec51cc514ac74e1435484bd58e",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
        },
        replay_thresholds,
        requires=("TREE-PLAN",),
    ),
    "TREE-OFFERS": Review(
        "923cc53dfa15b73fbf4a08269e9b752398da11b781ec199e8b5bb36c0e60c50c",
        {
            "tests/test_tree_addresses.py": "400690d25641e5ecf24d697361b3fd393b34a6d344346072b0c42fd917043e4f",
            "research/uncomputation/tree_clock_tools/checked/PriceOrder.v": "87e34b844a99412329b575cb180ecb2c337f6b10d9987f6ffff3c7a34691a06d",
            "research/uncomputation/tree_clock_tools/checked/check_addresses.py": "bf6088aa1b0dc8f412e7b3826945057342aac90f33f323dae9e5ad5a108cdbc8",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
            "research/uncomputation/tree_clock_tools/checked/price_rows.py": "c7ca56970abaafdd3721d1984ed8e7d0b9de5c20ace189baa8077fbed4aa2284",
            **WRITTEN,
            CERTIFICATION_SOURCE: "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "monograph/tree_labels.tex": "5946fe3b7cc2a73a580b3a9dc3728e7bec113bc22c21f181586ec91b8122dc53",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Distances.v": "e207ce29ee2d9a2205e0363433c544f13ad29f3375c553374af1e504ee59c54d",
            "research/uncomputation/tree_clock_tools/checked/BoardSwap.v": "5ec3fb8a3a349d28a7231056c975e7d3487870d88e4a3eb5635ec619306004d5",
            "research/uncomputation/tree_clock_tools/checked/VisitPairs.v": "2eafc3ee91149f9fd6b0c792476254940272ad3d2faa98c29832282e6e62afac",
            "research/uncomputation/tree_clock_tools/visit_search.py": "1b80ee6f39e4032dfb62b4efd69d9e2a8a98c047124145a8e1fe3369d753f30a",
            "research/uncomputation/tree_clock_tools/checked/visit_tables.py": "8dce1ae7343802a51a44ab116622a27f3a7045e62cdaa0c3340c74f7f6244dab",
            "research/uncomputation/tree_clock_tools/checked/full11.txt": "ef3030e1350084b0ce1dff10b0b2ebed01f23b5f2e4415c66fd51d9c0d30daf7",
            "research/uncomputation/tree_clock_tools/checked/full12.txt": "d66638e0c5a82b6e1c9ecd2da83e80d7dc774b8c8286d7b7963e3c7fe08c778a",
            "research/uncomputation/tree_clock_tools/checked/visit11.txt": "0b6c57c4baeba0f4e02a947b79ab2a05dbc3815ad46ee660b0298e6ad8aba946",
            "research/uncomputation/tree_clock_tools/checked/visit12.txt": "4ea9e0c48a42ca8118bf884ccbf1f380b64777ac782430b133d7d004320ae9bc",
            "research/uncomputation/tree_clock_tools/checked/VisitCut.v": "ab7e940e6d29cb4c6e2105d76b1147b747fc6caec7b3968efe255a01fccf3c20",
            "research/uncomputation/tree_clock_tools/checked/CheckedPrices.v": "0232c38e3604174306d567626e5dc9e10df02f5d425272bcc463e7f4461b63d6",
            "research/uncomputation/tree_clock_tools/checked/grid_code.py": "c2c0953accefe64010a0c7b700ca503ac4f10117564b5dcdb13a56cf77a2ef06",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/GridCode.v": "95782db4bc4efa9a750d434c1148d0f32675b1ab9dd4cf5f41a273e02bef4299",
            "research/uncomputation/tree_clock_tools/checked/IndexCards.v": "007f0135d6b233a4ce7b77593850a8926ad051d6ad854926a68d57a76b7e117a",
            "research/uncomputation/tree_clock_tools/checked/Raised.v": "2cc5c45b08bf7776505636fd59d12c9cd8494ef44269b844229e891017e7d92a",
            "research/uncomputation/tree_clock_tools/checked/VisitBranch.v": "2a1310844c5227100990247d8de03c882883299d9bc8109e066b12cc085e1c8d",
            "research/uncomputation/tree_clock_tools/checked/VisitCards.v": "e97cbe8b95b0e916cadbefd894e897b74aa72f816156ef8d5e8d3579a858e2e2",
            "monograph/tree_offers.tex": "5d65f813b7ff31d2c98c6476055a4539a07a5a417a929fc9188044682d838b12",
            "tests/test_tree_offers.py": "02bbf528961f810cfd7503bd90a3917ad00d303d64cc27a0dedd50396a35729d",
            "research/uncomputation/tree_clock_tools/visit_search.cpp": "95844f89cb328723b6840d0cc1d768bb0a4a10eb767c7275d4b4d67ea09c5112",
            "research/uncomputation/tree_clock_tools/checked/Weave.v": "3ae416de4a26e0856d12650d4344ea03f8a297f1c837ffe9f97714fb0cb23766",
            "research/uncomputation/tree_clock_tools/checked/Supply.v": "98bcaf639848b1bf82a019e90afe466527b6ab9e48201860b5a8abb3ef409dcc",
            "research/uncomputation/tree_clock_tools/checked/Offers.v": "78552bbf5fe2d9f2e8b96aa047c05a6b81611ae839e2a81ac4b5be6416238ac6",
            "research/uncomputation/tree_clock_tools/checked/Drawer.v": "b3d9c6758d8f18a5dd891b35f2fc5eefda0cdb48517dcf279bcd4f9d6027b660",
            "research/uncomputation/tree_clock_tools/checked/LocalRaises.v": "23b13583325dccf654e247b53fb4e2779f364cf8afda32c9b429640ba69ae475",
            "research/uncomputation/tree_clock_tools/checked/SwapCode.v": "4ac0330de79f85219bf5c71be51d6fde70a4b3d96f6f5b328c0c9ed94bff4b5b",
            "research/uncomputation/tree_clock_tools/checked/local_raises.py": "aba8f8457cbfd6cd0e899c0361b1d209d9649458ea629789bb1a889af9107261",
            "research/uncomputation/tree_clock_tools/checked/raised_rows.cpp": "96a8bbff26b2458cce506a522892a29d23b7e905d8b6e202a2f01a295b61d3b3",
            "research/uncomputation/tree_clock_tools/checked/BinaryRaises.v": "dfe35729c589910df241801f506e8c75b5b6470c0c4236f024ecabf499cfeafe",
            "research/uncomputation/tree_clock_tools/checked/IndexedRaises.v": "561cdce7afc037bc75ee53c642c501ddf812431725b3cfcdff7ab7fc4a877ba8",
            "research/uncomputation/tree_clock_tools/checked/check_eleven_raises.py": "cd6b231b1d9f0bb10468c8acb19fb06344eb2f57f603a500f3f011cb645326ab",
            "research/uncomputation/tree_clock_tools/checked/raises12.txt": "5bfd88b5cd6c69e43a14f2579436fc827724f6929d00adc8c6bd8da4bdbcf645",
            "research/uncomputation/tree_clock_tools/checked/check_supply.py": "982f07acadf4d893ba59e88afaf0683ec14a35c5c96f86f86f02cc23c625dabf",
        },
        replay_tree_offers,
        requires=("TREE-WEAVE", "TREE-CARDS"),
    ),
    "TREE-SPARE": Review(
        "90b9756658ef8fa544dd7b48a35ba08e2d9b192021debb84210f5115236b5100",
        {
            **TREE_BRANCHES,
            "monograph/tree_spare.tex": "ddec86582641c203c8f3c6771d3343330c3a09585b72117d85ef799828e6a272",
            "tests/test_tree_spare.py": "b9b8fdb96a8c4ea54f33724e370c5aa8b32d7e198b57542b0afdc0e7f4c682f7",
            "research/uncomputation/tree_clock_tools/checked/Prices.v": "6a1cbcd4d2c4f92d48ef6bc4cabbeb22895d4e96e4b18b149bb7b4b38fc2715d",
            "research/uncomputation/tree_clock_tools/checked/NoReturn.v": "b1659a378c7752555e97e9157bdcaf35177994bed5f01df14376eff49f3f6142",
            "research/uncomputation/tree_clock_tools/checked/Visit.v": "a9ecfe26bc66316ce37d6f65fc0ca77181e31cb2f746bc382a78e5b74641f8e0",
            "research/uncomputation/tree_clock_tools/checked/Six.v": "a5bf3bdac22b93101c9d179dff80adca2ff52a94457f2598d4a212e6509e0c97",
            "research/uncomputation/tree_clock_tools/checked/Spare.v": "2c9bb9ca7cea061dbf394304c3b4b784fea9b222e55d9077d4bec1dee806b242",
            "research/uncomputation/tree_clock_tools/checked/Reserve.v": "9dace0571c6b70f79cde83e47abdc7dcfb6cfba8b8df3eb83488c4ca29dfe598",
            "research/uncomputation/tree_clock_tools/checked/Handoff.v": "86ddcb688c6ae57fd3e629279b1de475c38f4e0f40d6d0212000acfa3765c092",
            "research/uncomputation/tree_clock_tools/checked/check_spare.py": "33dbe7deb3f9a22d8b520d5b17683aa60f69dd76bd35aa4a59b18eea952fa117",
        },
        replay_tree_spare,
        requires=("TREE-NINE", "TREE-TEN", "TREE-ROUTES"),
    ),
    "TREE-SEVEN": Review(
        "75e526bc9b81c5b2bd4cad5fc7bb05f144f2840fd5d8139f25dd46fec0f76253",
        {
            **TREE_BRANCHES,
            "monograph/tree_seven.tex": "b239dc0d41626fe8b5200d35d4951b31821b03b751c98f98918b6da90fa247aa",
            "tests/test_tree_seven.py": "4e09cf652097458a5b6b60d40269f86115538dfd5b91c3df3154cfdc18971d62",
            "research/uncomputation/tree_clock_tools/checked/Budget.v": "e558d4d1fa99ccb5292c771f9aac2f9b7bae257918a7291e02470f43f700f60a",
            "research/uncomputation/tree_clock_tools/checked/Nine.v": "da692a713e06ef9d71a9eef55b8bb78508e78edf7422f34375d0f62446194129",
            "research/uncomputation/tree_clock_tools/checked/Watch.v": "341f3dd305bcbf530f49d15062020c755851252076b06ea51dd755400443abf3",
            "research/uncomputation/tree_clock_tools/checked/Seven.v": "839f71242ee7d77e98af17514a089686e375d39d55efae3089ca49147cbe74ad",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Room7.v": "1243626d88641f3ad720f30f05aa145ad87f18778687dd859c1460bae31a94a4",
            "research/uncomputation/tree_clock_tools/checked/check_seven.py": "ce6f5da35a80a99a7a8f8a04a06b612ddfbbef7592e10e0740bbb8e051fce899",
        },
        replay_tree_seven,
        requires=("TREE-CARDS", "TREE-PHOTO", "TREE-TEN", "TREE-SPARE"),
    ),
    "L-63d": Review(
        "795e7b3409565afbdd2b8b1fb01ea95457464d11dd0e0a9fe3d8815c88d92154",
        GATE_EVIDENCE, BatchReplay("research/frame/check_gates.py", "L-63d"),
        requires=("L-58a", "L-58c", "L-58d", "L-58f", "L-58h", "L-94c", "L-94f", "L-63e"),
    ),
    "X:thiele_machine_math_spec:spec:lambda": Review(
        "3a6ce259ea65af2752bd2b5afaa85b358072fb91f3a416577324d0c484b54ba2",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:lambda"),
        requires=("X:thiele_machine_math_spec:spec:branch-run",),
    ),
    "X:thiele_machine_math_spec:spec:blindfold": Review(
        "e38ae913b3e105b67085feaaed3f4e831495485a8ebedcc0b189841bf3990937",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:blindfold"),
        requires=("L-110",),
    ),
    "X:thiele_machine_math_spec:spec:listing": Review(
        "fbc76086e9b8d032f5ef2da1b47581f9982775a47f687b6d83fd179e8d8ac4e5",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:listing"),
        requires=("L-50a", "L-115", "L-115b", "X:thiele_machine_math_spec:spec:diagonal"),
    ),
    "X:thiele_machine_math_spec:spec:computes-reading": Review(
        "8d431e12fa068f2bd14fde1108bb54c7907ad04b55334805ff2fd933e5d04781",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:computes-reading"),
        requires=("X:thiele_machine_math_spec:spec:three-definitions", "X:thiele_machine_math_spec:spec:late-look"),
    ),
    "X:thiele_machine_math_spec:spec:computes-pressed-reading": Review(
        "4a0039f23cb787f6d0e7eb5d5ff9be1c4e61e56bfbc0d56be7130bf2ffa30d94",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:computes-pressed-reading"),
        requires=("X:thiele_machine_math_spec:spec:computes-pressed", "X:thiele_machine_math_spec:spec:late-look"),
    ),
    "X:thiele_machine_math_spec:spec:direction": Review(
        "475bb5a17eaba8a73979708f0132edd86f312b7bd07a35e5f72733dec9d21c15",
        COMPOSITION_EVIDENCE, BatchReplay("research/frame/check_composition.py", "X:thiele_machine_math_spec:spec:direction"),
        requires=("X:thiele_machine_math_spec:spec:settles", "X:thiele_machine_math_spec:spec:late-look", "X:thiele_machine_math_spec:spec:blindfold"),
    ),
    "L-71b": Review(
        "e05cde880ea201c8b44a853327025ecbcb7952c0bc02638164263dbfcb5dd192",
        DIAL_EVIDENCE, BatchReplay("research/frame/check_dials.py", "L-71b"),
    ),
    "L-114b": Review(
        "e9bd9cff0518afd66491c5767bdbc4aae3dbc9024d62562a04c0d465d168ad9c",
        DIAL_EVIDENCE, BatchReplay("research/frame/check_dials.py", "L-114b"),
    ),
    "L-84b": Review(
        "3c0b9b4521ca0ac51850b934111659ecee2d479143474a92649005fb687dc17b",
        DIAL_EVIDENCE, BatchReplay("research/frame/check_dials.py", "L-84b"),
    ),
    "X:thiele_machine_math_spec:spec:continuum": Review(
        "afa0197471e020555f6b93bcd472027e1cd3f9d9eb5434c439e3f7a0421a207c",
        DIAL_EVIDENCE, BatchReplay("research/frame/check_dials.py", "X:thiele_machine_math_spec:spec:continuum"),
        requires=("L-114b", "L-84b"),
    ),
    "X:thiele_machine_math_spec:spec:casper": Review(
        "2c0ce53031fb7cc39984c1c7edddd57fe3dd74cad57afd52cf713646cc764695",
        COPY_EVIDENCE, BatchReplay("research/frame/check_copies.py", "X:thiele_machine_math_spec:spec:casper"),
    ),
    "X:thiele_machine_math_spec:spec:casper-examples": Review(
        "5267b33ec017b16d10b211b0fc050df8eb20f3f02e15a95dfdb7909285af07f6",
        COPY_EVIDENCE, BatchReplay("research/frame/check_copies.py", "X:thiele_machine_math_spec:spec:casper-examples"),
    ),
    "X:thiele_machine_math_spec:spec:gas-floor": Review(
        "9b2793a05423c136388858c03f58c62167b889d77134fcd282bdb73526d579e9",
        COPY_EVIDENCE, BatchReplay("research/frame/check_copies.py", "X:thiele_machine_math_spec:spec:gas-floor"),
    ),
    "X:thiele_machine_math_spec:spec:gas-arith": Review(
        "13eed8742197c05df6ff63c537644f616fd1b12b5d853a18e7c7f742c820f2e7",
        COPY_EVIDENCE, BatchReplay("research/frame/check_copies.py", "X:thiele_machine_math_spec:spec:gas-arith"),
        requires=("X:thiele_machine_math_spec:spec:gas-floor",),
    ),
    "X:thiele_machine_math_spec:spec:base-fee": Review(
        "95eb21f2708d8648895291bd9e1b795fa9599215a8a2c2cd3b5001c9d4fb5b1d",
        COPY_EVIDENCE, BatchReplay("research/frame/check_copies.py", "X:thiele_machine_math_spec:spec:base-fee"),
    ),
    **{key: Review(STRIP_SCOPES[key], STRIP_EVIDENCE,
                   BatchReplay("research/frame/check_strips.py", key), requires=deps)
       for key, deps in STRIP_PREREQUISITES.items()},
    "X:thiele_machine_math_spec:spec:two-climb": Review(
        "09457daf055a743848b28b011b24b1166bf14f01c5cc39005d99ceb96eca5977",
        COUNT_EVIDENCE, BatchReplay("research/frame/check_counts.py", "X:thiele_machine_math_spec:spec:two-climb"),
        requires=("L-27", "X:thiele_machine_math_spec:spec:three-roads"),
    ),
    **{key: Review(scope, SCOPE_EVIDENCE,
                   BatchReplay("research/frame/check_scope_reviews.py", key), requires=deps)
       for key, (scope, deps) in SCOPE_ROWS.items()},
    **{key: Review(scope, COPY_EVIDENCE,
                   BatchReplay("research/frame/check_copies.py", key), requires=deps)
       for key, (scope, deps) in EVENT_ROWS.items()},
    "RELIANCE": Review(
        OBSERVATION_ROWS["RELIANCE"], OBSERVATION_FILES,
        BatchReplay("research/pointer/replay_observations.py", "RELIANCE"),
        requires=("X:thiele_machine_math_spec:spec:base-fee", "L-65"),
    ),
    "PRICE": Review(
        "c03b2979b32177b1c97c6f84e688400b4996c757b8332ff9b4faef5acced2f2b",
        {
            **WRITTEN,
            "research/pointer/amendment-1.md": "56c83381c65a8e26eac6d37fb23e9604511db2c928e946406e5ef251c72f3cd3",
            "research/pointer/amendment-2.md": "1a31c314f4640d7c482364b5897446aab519df66898af79084fe7572e4baf8df",
            "research/pointer/amendment-3.md": "8c4fa8d99e392d1bedc69dccc089d392a5f8a700561be5558811cf02f0bc2a25",
            "research/pointer/amendment-4.md": "fb198ec580ebf464a1f9dc90e9edbf5065e55e3cdcf1da7c16fccb25ef32b343",
            "research/pointer/amendment-5.md": "ff9b3674eee70535cc9d32b046194f71a26742c6a1354a17726a1c3c1a885902",
            "research/pointer/paid/README.md": "5b74e7fdd1314bfb40c24deccc36f61d9eb4f8ee999ef20b5e7653bee5db8c4d",
            "research/pointer/paid/ReceiptTrace.java": "5c739ea02c47a67a96cad24b9fb6347c87e1dbba3034fe9001e418cb5ab8e3b7",
            "research/pointer/paid/collect.py": "8e5e4e2b7ecb85b2e32f4555cc51170d1a1ffec9894070abcba6565f49af1ad6",
            "research/pointer/paid/fetch.py": "ec17d9fdf05beede5a3ca6b95eb9f6625e51c157bc1a181357334ced4c763475",
            "research/pointer/paid/instrument.py": "6b9fa0d2ed07398ef0838b968187dafd5b1860f7b1f2c7227fb93432dbae81fb",
            "research/pointer/paid/jars.sha256": "2981553627bb2712db7b4fa63a4af45afc21b8a027152ee8d4697ba9481c7bca",
            "research/pointer/paid/observations.json.gz": "a8ba05bfe73faf151eff8e75a28904873e5a4903980d710e79fc5178c5eb9d61",
            "research/pointer/paid/replay.py": "d4bf3137fa79c2a1330db156c4d88a9b52f723901a170778edd9f42ed31c1cf4",
            "research/pointer/protocol.md": "e51ebc1152933a0d14d189c214626c53e5bac48368e2fb0138027fdf1fe06477",
            "tests/test_paid_messages.py": "115e0096b07d9a1b51a810e608069503346e5bb9245f34616b79695c2a416115",
        },
        replay_paid_messages, requires=("RELIANCE",),
    ),
    **{key: Review(scope, OBSERVATION_FILES,
                   BatchReplay("research/pointer/replay_observations.py", key),
                   requires=("RELIANCE", "PRICE") if key == "L-71c" else ("RELIANCE",))
       for key, scope in OBSERVATION_ROWS.items() if key != "RELIANCE"},
    "POLICIES": Review(
        "fc64974fa4fadf6605af06c001fc71e00b72074abd9e27f0d2e9bc9d220f88a6",
        {
            **WRITTEN,
            "research/policies/protocol.md": "442ff88addb6aaeab797ffe745bee7acdd6a76b414206e3d8330f271c2c16a6d",
            "research/policies/measure.py": "1e35ac715c98a47a071695d1c0da9d0005ff41db4c6ee343cf2831f1be6b2715",
            "research/policies/trials.jsonl": "95cfff6b030e82026e77133cb1005c62741ff431df5ef099f7d5e969ec643ee0",
            "research/policies/analyze.py": "dc72e552451bfc90d74c0695f3c8bf642a815d90bc9194c4658889df0d7220b7",
            "research/policies/results.md": "83c95fb81f2b4bd6df1198f04ff776a5bb3f1fb62db8c3e3bbd3767f2a2a6791",
            "monograph/two_readers_test.tex": "17a1ef718610ced5396607c36b113223179249783bb27c0df0e00a312deef57e",
        },
        BatchReplay("research/policies/analyze.py", "POLICIES"),
        requires=("L-65", "X:thiele_machine_math_spec:spec:fee-bond-budget"),
    ),
    "L-42": Review(
        "eb586532f6eb38fd0b5ad6148ff82aa244d8f6825434a99419178273dbeca4b0",
        {
            **WRITTEN,
            "research/frame/check_refunds.py": "fed8fc5c719ce4178dda554d833ff828f499f43dd3d68c40cb7854918e20a0fc",
            "research/frame/refunds.md": "014bb1bfa91932c3ee9b3efc36337354c12b43d68aab7b01eee86f9f0009707b",
            "monograph/checks/ch11_counter.py": "12e7d689112cd533a336f8d4f6438aee94a7c7f481f185905f21b6966bc3c9a6",
        },
        BatchReplay("research/frame/check_refunds.py", "L-42"),
        requires=("X:thiele_machine_math_spec:spec:gas-arith",),
    ),
    "X:thiele_machine_math_spec:spec:turing": Review(
        "b83e4b6cabae8eab00adf2043bb397d2dfab940f50937a6aed8813cd5371dee8",
        {
            **WRITTEN,
            "research/frame/check_turing_source.py": "1d273c06a815ff58d3d1dbc635aef524a879ac23932aaa07637f805b56ac0313",
            "research/frame/turing_source.md": "567b112bff52e62b2ec1ddd93b5ffa918e0c761c0df558965652b377b4c147a9",
            "monograph/checks/ch23_shown.py": "3808a9a5440af3dc0fa4d1562c2355c70110acb9446fe54383a64a15dbccb833",
        },
        BatchReplay("research/frame/check_turing_source.py", "X:thiele_machine_math_spec:spec:turing"),
        requires=(),
    ),
    "X:thiele_machine_math_spec:spec:turing-record": Review(
        "3a37681b736fbbb1afd08b166bffd30c2d4f4d20fefa4d7a61e7280bb185920b",
        {
            **WRITTEN,
            "research/frame/check_turing_source.py": "1d273c06a815ff58d3d1dbc635aef524a879ac23932aaa07637f805b56ac0313",
            "research/frame/turing_source.md": "567b112bff52e62b2ec1ddd93b5ffa918e0c761c0df558965652b377b4c147a9",
            "monograph/checks/ch23_shown.py": "3808a9a5440af3dc0fa4d1562c2355c70110acb9446fe54383a64a15dbccb833",
        },
        BatchReplay("research/frame/check_turing_source.py", "X:thiele_machine_math_spec:spec:turing-record"),
        requires=("X:thiele_machine_math_spec:spec:turing", "X:thiele_machine_math_spec:spec:turing-marks"),
    ),
    "L-109b": Review(
        "979d159d87ee0e1968f98c7252f18ef2ce9205e18616d1400dcb000cf40432be",
        {
            **WRITTEN,
            "research/frame/check_turing_source.py": "1d273c06a815ff58d3d1dbc635aef524a879ac23932aaa07637f805b56ac0313",
            "research/frame/turing_source.md": "567b112bff52e62b2ec1ddd93b5ffa918e0c761c0df558965652b377b4c147a9",
            "monograph/checks/ch23_shown.py": "3808a9a5440af3dc0fa4d1562c2355c70110acb9446fe54383a64a15dbccb833",
        },
        BatchReplay("research/frame/check_turing_source.py", "L-109b"),
        requires=("X:thiele_machine_math_spec:spec:turing-record",),
    ),
    "L-P19": Review(
        "2958ca340a668dd3268362683e147e92adab29e3683220d97f811f20de57a2ca",
        THERMAL_EVIDENCE, BatchReplay("research/frame/check_thermal.py", "L-P19"),
        requires=("L-83", "X:thiele_machine_math_spec:spec:outside-room"),
    ),
    "X:thiele_machine_math_spec:remark-after-spec:run-count": Review(
        "730999135b78dd2040241d9ba476304a2e3e3d24c437ebf8f2f3be15128b671e",
        THERMAL_EVIDENCE, BatchReplay("research/frame/check_thermal.py", "X:thiele_machine_math_spec:remark-after-spec:run-count"),
        requires=("L-P19", "X:thiele_machine_math_spec:spec:run-count", "L-19", "L-76", "L-114d"),
    ),
    "WIRES": Review(
        "08c2ca0321d060267b8258297f6b1c3323dc1f800e399ba35e08b9fcbee26639",
        {
            **WRITTEN,
            "research/borrowed_room/and-tree.md": "7d92bcc6a3f1a8db292fc3bbbcb6690b99ddbbdce9af66145153347822721259",
            "research/borrowed_room/Wires.v": "e2a563e536a9b17c4b4b1fc44a80dafc094aba06c01b5b796c93754cff04013b",
            "research/borrowed_room/and_tree.py": "ebce94381049cbf29d263f2ca9586439d7103d00c68d9260f21a46588ed49b5a",
            "research/borrowed_room/check_wires.py": "8f512c2c805a51723a44b121affe9712f15ea7250e098b95cd28bc88abd31e4c",
            "research/borrowed_room/and16-balanced.ccx": "8523bda52e3584fc99df35fb3ec1f3380a64ffe8c7de1fb1c1a1d74feb3b011e",
            "research/borrowed_room/and16-regrouped.ccx": "746a450a35ee4688192389ec828f3ab00caec9d286833d1360bde6bed4af218b",
            "monograph/occupied_wire.tex": "5d17c9bc048485ad6796d36a8f82bb9f7d64df12fe282cdd7add42bd5a85ac03",
        },
        BatchReplay("research/borrowed_room/check_wires.py", "WIRES"),
        requires=("L-T29",),
    ),
    "TREE-GENERAL": Review(
        "f2d291853d5a7d02960914138284506254dd19d5a6c4f188d36eea86730014a2",
        {
            **WRITTEN,
            "monograph/forest_clock.tex": "34f5ef6af70024d629129bf3c69204c87dc954c0d7327a390391eba3f10e8856",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "research/uncomputation/decomposition/graphs/Sink.v": "f01887a5b09a2156c487bd31f600967a4d50f31b6cadc2a3355f6ca89b3baae3",
            "research/uncomputation/decomposition/graphs/Forest.v": "4962fef37ca58a2c5283534abd7d786aca646803eb358d5cd40e4faa208f7c94",
            "research/uncomputation/decomposition/graphs/Forks.v": "2ba78ed595aeee6bb6a99cd9c63400f3c03b3e4a3855a8072336ba6a610049fa",
            "research/uncomputation/decomposition/graphs/Four.v": "38f05dc7c0f9b3fbb710bc254aa8e1bfb6d65421323bb0e6fbd4493909a0c2d0",
            "research/uncomputation/decomposition/graphs/check_forest.py": "51b496e53a46431272d4134f1e68de0f0fb346b1b67f293f86e5a5f1bfc4d250",
            "research/uncomputation/decomposition/graphs/forest_clock.py": "461fd1543aeff92ea3896791f96301c686b3297364331d923ab84a2545d55d31",
            "tests/test_forest_clock.py": "21b9c455461e71c7a7cd18c4d81e9a7423fbbfded16b2ee98df3e9a3c4d60468",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
        },
        BatchReplay("research/uncomputation/decomposition/graphs/check_forest.py", "TREE-GENERAL"),
        requires=("SET-A", "SET-B",),
    ),
    "BORROW": Review(
        "c016084f22596fc16788ee95ec41b25b02ee8279ba1cbddaa97770bd2fc33827",
        {
            **WRITTEN,
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/borrowed_word.tex": "2fe755ec68cba48de01f99f63c2b52ab144b1a6566b605ee167bb1a5e6d4f42f",
            "research/borrowed_room/check.py": "172d86b916867742b1bc560749825fc22b3316807cd9c103c7f4f7118e1c4404",
            "research/borrowed_room/Envelope.v": "e72c756d5ddeb8f01ba0ff506f53ab26bb5f62fc3dc55f0c20392c3d5c3c17ab",
            "research/borrowed_room/Envelope.lean": "a532aabcbd6f1fd45a5bbe20aebc96d45d0b360ddc48bea2dae754626f1534c0",
            "research/borrowed_room/check_envelope.py": "798241334a4de005b848166f849d290f73eb286aa986bb0ce5cb94e386c1b600",
            "research/borrowed_room/README.md": "2d00dc0671e9a5181e686c409d4781dd2d5da28b017cf871ed51f7a937ce7de5",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        BatchReplay("research/borrowed_room/check_envelope.py", "BORROW"),
        requires=("L-32",),
    ),
    "RULER": Review(
        "4aa6d62e36e0be7d0ca09c1c943afb422009ffd5c4808646fb3a60c1e5d08878",
        {
            **WRITTEN,
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/reading_room.tex": "d928b1c312554d79b2b8410543f19782947117a6c0da12eb0b7363e888e36f0a",
            "research/frame/Lamps.v": "c230180da19425a9e8725a04945b24db1d64c40fd9020ef36f4695b3b97690ce",
            "tests/test_lamps.py": "b10d4fbb71c11aa2d0d372f85f950c742d598ff5038b1c116cdc9d42c7acc765",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
        },
        replay_lamps,
        requires=("L-36", "X:thiele_machine_math_spec:spec:walking-arrow"),
    ),
    "CAMERA": Review(
        "eec1675bbb235b53e0068f42b4f63530fa5a4e6787579029c46fdc3e4738f5ed",
        {
            **WRITTEN,
            "research/renderer/Rail.v": "0ecdc597079db1fe720529030c7e4e6e5cd27e4aa5ada447ad80bd9a6e7fb267",
            "research/renderer/README.md": "9b7afa068fd9623dfe8e6c30b21e73e7bf1ce6f08e890410dee5bb9de083afc9",
            "research/renderer/check_rail.py": "4fd24b10e17c524b98ca6bc3b69d095b30e858bab00a54e785d9fb5ed60a704a",
            "research/renderer/handoff.py": "d9e4a17678e2526414d575b4598f5eb7c9a086515cb981a7a8c561caea45d59e",
            "research/renderer/handoff.png": "70289ba40fee71eea68848b7a38d9043c581cfcf25e39027926188a4d94ff55d",
            "monograph/camera_rail.tex": "9128f5e505ae842aac2bd52def8bb7891ca9b3cde03b9f3e5d5598f744d3c382",
            "monograph/checks/ch16_reusable_drawer.py": "4e1bb6d501a68002247cf519d8fa84b1114f1a5f90628d7f242a0cf0e97cf19b",
        },
        BatchReplay("research/renderer/check_rail.py", "CAMERA"),
        requires=("L-63f", "L-117j"),
    ),
    **{key: Review(scope, COMPLETION_EVIDENCE,
                   BatchReplay("research/frame/check_completion_pass.py", key), requires=deps)
       for key, (scope, deps) in COMPLETION_SCOPES.items()},
    **{key: Review(scope, LAYER_AUDIT_EVIDENCE,
                   BatchReplay("research/frame/check_strip_layers.py", key), requires=deps)
       for key, (scope, deps) in LAYER_AUDIT_SCOPES.items()},
    **{key: Review(scope, BRANCH_AUDIT_EVIDENCE,
                   BatchReplay("research/uncomputation/check_branch_review.py", key), requires=deps)
       for key, (scope, deps) in BRANCH_AUDIT_SCOPES.items()},
    **{key: Review(scope, PACE_AUDIT_EVIDENCE,
                   BatchReplay("research/frame/check_tree_pace.py", key), requires=deps)
       for key, (scope, deps) in PACE_AUDIT_SCOPES.items()},
    **{key: Review(scope, VISIT_ROOM_EVIDENCE,
                   BatchReplay("research/frame/check_visit_room.py", key), requires=deps)
       for key, (scope, deps) in VISIT_ROOM_SCOPES.items()},
    "ALG-TREE": Review(
        "1a00caa6b06e5ace5b9e75c7488cefab7467da794b8ef36676e40ff7f6216af2",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "monograph/tree_calls.tex": "1801175545af341a1688ee5e9c2168e553e65f5267a231da20d280dd945b7011",
            "tests/test_partial_calls.py": "2a166bdfebb5ab3c638f1940e6caba6e2f6a710c1fc7192266e11aa2984bfa2a",
            "research/uncomputation/algebraic/Carry.lean": "6747736a0b48fdcaac0823cf9c041e8f9db243b2c882195b9d3aec5e4a87e84a",
            "research/uncomputation/algebraic/Four.lean": "bca83d98e1a48184521224ef4dacec9a0a9dc4b31a8b450f2e13b8e2b0864e05",
            "research/uncomputation/algebraic/carry.py": "047a239d9f3711b734a71a963ad6da926fde8f325e6457e4f2ca1078384d05a2",
            "research/uncomputation/algebraic/README.md": "3892fd27fcb170bdf42b85b00c9908e77127695a61fbe960f67acd83d2aa09d4",
            "research/uncomputation/algebraic/verify_all.py": "49a97609916846ef553a6eb5f9d40c08f9b1d472f7bcf02f3c5e937c9d5f1d7a",
            "research/uncomputation/algebraic/verify_hybrid.py": "141f424a86651511fe1a466014a43ee03eba0578ae90ad716a3c9fd02714ab08",
            "research/uncomputation/algebraic/regprog.py": "fb0c20cae0ec9387f49707b60cd3ff5ee06e6533a328f743b2bb633ba92e78f3",
            "research/uncomputation/algebraic/control.py": "6575210a92d78c4f885a202a2e08ca3ded86ef8d7c31cef622716308cdef13d7",
            "research/uncomputation/algebraic/table.py": "fd7ec886bbc3c8f42c377de067ed1629dca8041fb80cc7c3b26f9fa508bec940",
            "research/uncomputation/algebraic/pebble_marks.cpp": "57fbbc52ee0736cf7bebe10d03b1ec36251e1d30d1c9ceab782431fa9a1c43ec",
            "research/uncomputation/algebraic/results.csv": "595132eb5e3d175e63df2e0026ad896a1d964abd8a6526c020313c189878378c",
            "research/uncomputation/algebraic/results_hybrid.csv": "666797e99aee11797c492aa718d653f32ef7cc24f1e8c2e21a4e5d3f5954e51d",
            "research/uncomputation/algebraic/out/verify_log.txt": "e7a7379c4cd200f9bcd4576674bf9a9d138c8fcd92f10da7b7fbf27de91b2d14",
            "research/uncomputation/algebraic/out/table.md": "95f0800d4e45f62e78a9451206d4bde7bf9f3d2d428d75b48a7953b7ae33645d",
            "research/uncomputation/algebraic/out/black_room_check.txt": "a7304047b660932480d384caf4a7daa88984f15dbf782a9723ac894b3b6c19a5",
            "research/uncomputation/algebraic/out/play_h1_S3_E0_reach.txt": "8b51ae9213e4c05c679da0fa5b4decc60ade2bcf3d471b0a9e61b927610be671",
            "research/uncomputation/algebraic/out/play_h1_S3_E2_clean.txt": "8d5f3d843c5b5743eaf6c5925159e675ffa1fbd815f2b8ced5536739d9303ec8",
            "research/uncomputation/algebraic/out/play_h2_S4_E0_reach.txt": "66eb72460850b4b8cec253f272955ff0b2c7e135f3d85fb2ace779dde02578e6",
            "research/uncomputation/algebraic/out/play_h2_S4_E6_clean.txt": "5cfa4882395901f01546bed126fd5437fe7a57a97910263adbe5552203df8840",
            "research/uncomputation/algebraic/out/play_h2_S5_E6_clean.txt": "ed960b60be88d571021270361c548b5e6a2a958a0d40b71cb631560f48b3af72",
            "research/uncomputation/algebraic/out/play_h3_S5_E0_reach.txt": "3e70b5c7285cee19af596dd73cd85446b5531321d842a5982d840e50a8be45a0",
            "research/uncomputation/algebraic/out/play_h3_S5_E14_clean.txt": "bf9ece095c7e9930d709c558f1197a2da7842ee7be27fa8afa0286a39e2733f9",
            "research/uncomputation/algebraic/out/play_h3_S6_E0_reach.txt": "234e51f5f93ef63e7ecef3c7b66b755d0c45f4add1f5b9d522f07b0dda8eeece",
            "research/uncomputation/algebraic/out/play_h3_S6_E14_clean.txt": "865c7adffd719a897ccff0843fe12ba90dcea8d11b094858b823ed26ed70e8aa",
            "research/uncomputation/algebraic/out/play_h3_S7_E14_clean.txt": "ed7a6144c22eda01c868922e2a5f48482913516a8628434e0cb423fda83cf4cc",
            "research/uncomputation/algebraic/out/play_h4_S6_E0_reach.txt": "355a5cd3bdffe4be82f5cf5ce0e04925f1180f261c5485f57f40ac5f9cafe012",
            "research/uncomputation/algebraic/out/play_h4_S6_E14_clean.txt": "ef38ead6c58214bf643a4a699a706382d4d7a49aaa2d716ce3af4cf8a7fb0cbe",
            "research/uncomputation/algebraic/out/play_h4_S7_E0_reach.txt": "3b4e1c2bd831836c6f7fcfc48a0ec2ba337957bf26090bced6ec2d15ae58094e",
            "research/uncomputation/algebraic/out/play_h4_S7_E14_clean.txt": "0ddfef3e0b061c460296b49e67a2b3d957b025894350016047f54a5eb92d6758",
            "research/uncomputation/algebraic/out/play_h4_S8_E14_clean.txt": "d0b852cbed010b31b5074e33da2516980de49dc983fd3f496eec8e5a41eb0d35",
            "research/uncomputation/algebraic/out/play_h5_S7_E24_clean.txt": "06e5fcf7d47b190d473febd4e8b385e39d8f44b95f34f227cee104ba7bd51be5",
            "research/uncomputation/algebraic/out/play_h5_S8_E0_reach.txt": "1a4cbcb8253e7a04276a01cca2d24b41111907f985e132ad9a51465dab86437c",
            "research/uncomputation/algebraic/out/play_h5_S8_E16_clean.txt": "a60983f724fbb426b18a83a3ef9b960c070cdd9c175fa4d413f434cbab77d62e",
        },
        replay_algebraic_tree,
        requires=("TREE-CALLS", "MARK-DATA"),
    ),
    "ALG-CHAIN": Review(
        "cc75c61866453b405ce26caa3c90dc6b066c93e92d82f4b159598fc322be649a",
        {
            **WRITTEN,
            **{name: pin for name, pin in ROOM_EVIDENCE.items() if name.startswith(LEAN + "/")},
            "monograph/chain_prices.tex": "25c546abdd00e7bbd43901646703c9caafc638958285bd8dedc7c010dcd32f9e",
            "monograph/chain_reads.tex": "d758871e9c3f3442ebeffc5fa2e98b4b69bfbf1f99a7e16454fe2251e16e4155",
            "research/uncomputation/algebraic/chains/WordChain.lean": "7267d89eadc84ca4a56c494a266c78a9e80bb82485a559a504c259df30c1f6fd",
            "research/uncomputation/algebraic/chains/README.md": "73436e689806a690adda3a89c2369e9e267945f39fb9a3e959dc121f37ba81f8",
            "research/uncomputation/algebraic/chains/chainprog.py": "7ba403dc687c5cb7e25d46accf6502ca092fa3c1584da4d6d20dc83f8ae4ed21",
            "research/uncomputation/algebraic/chains/strip.py": "6424d4e9f85fc584d84b9c9b5d27ed7857a3a1def97bb079116e7918013704b5",
            "research/uncomputation/algebraic/chains/onebit.py": "0dbf2d505ac8793347783da810caf701f8d6b0556e783639fb5ec561aeb23eb4",
            "research/uncomputation/algebraic/chains/analysis.py": "d2d04cebcc29d298d36dcb6c1a0c5cc2bc7b8db08d179773979d5a2d7c0f4682",
            "research/uncomputation/algebraic/chains/tables.md": "80a50c06f3d919aa394c68c8ffde4f7d5eb0002f8fe9d76d3051c5eda0a5cfb7",
            "research/uncomputation/algebraic/chains/pebble_regcheck.py": "b87f6b5dfee73a1276bb50ae62ba6d92d8d6ceeed6a497a2f7c85f795519fb1c",
        },
        replay_algebraic_chain,
        requires=("BINARY-CHAIN", "TWO-READS", "L-T14", "L-T18", "TOUR"),
    ),
    "TREE-PREFIX": Review(
        "5d980a69ac089f16c826295f2dd219d37895319c54bbffbf91ccdccddf1d05b7",
        {
            **WRITTEN,
            "monograph/tree_handoff.tex": "0ef590da9deaf5f8bae4e2dbce61152b16ebcc6aab1a5ad94c6de702992533d8",
            "monograph/checks/ch22_tree_walk.v": "a08d36aad81046af0aca35dbbf0d80ea423d37f6024d1a71bd9c31003ad71926",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "tests/test_timed_visit.py": "3411d56d3be0a16cdaf2025144e746e071c2b2276dfa8ceaeb35ff93244bce85",
            "tests/conftest.py": "f6ee292b3b13e5e3edc328a163430e0fc7d6e06bde711b256fb247ae80a55522",
            "research/uncomputation/tree_clock_tools/checked/TimedVisit.v": "fa4f19af2576ddc3628f9fac38165c05276da4b26ce0127dc5c650fed121b77f",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/Crossing.v": "a419bb4f3c381ba0585548893f90b47454117137fad9f2c6ca97db33c93988cf",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Watch.v": "341f3dd305bcbf530f49d15062020c755851252076b06ea51dd755400443abf3",
            "research/uncomputation/tree_clock_tools/checked/Exchange.v": "b94245b180748ea749657b8dc64491732215c23d99187602cd2469f876e4a378",
            "research/uncomputation/tree_clock_tools/checked/ParentVisit.v": "c45d1b9b7b572b348e86e9e700bbe39ed492c627eedc7a83fd9c2370324d07db",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
        },
        replay_timed_visit,
    ),
    "TREE-ACROSS": Review(
        "4cab7ad7221d2ce23b011570f31fdc07db082c740deff560890a9d05882a12cb",
        {
            **TREE_BRANCHES,
            "monograph/tree_seven.tex": "b239dc0d41626fe8b5200d35d4951b31821b03b751c98f98918b6da90fa247aa",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "research/uncomputation/tree_clock.cpp": "589e8f93eb43bd230470637c045286c0fd25a5eecbbb1e1c917657a0dfe31d31",
            "tests/test_tree_exchange.py": "101a6d52e5188f76f874b9c482ba3cfc3c9161125c38fb7ec00fca77bea02705",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Watch.v": "341f3dd305bcbf530f49d15062020c755851252076b06ea51dd755400443abf3",
            "research/uncomputation/tree_clock_tools/checked/Exchange.v": "b94245b180748ea749657b8dc64491732215c23d99187602cd2469f876e4a378",
            "research/uncomputation/tree_clock_tools/checked/Across.v": "ffa1cf02df36f57f8d805c6d9c8f5a2c29bc704ed35fb9436b0290ff0e87ffda",
            "research/uncomputation/tree_clock_tools/checked/check_across.py": "6ddc04a3b1f26a3042f4d2f2db095f0d1e3afb7f99a1eba4c18b044d03c6a361",
        },
        BatchReplay("research/uncomputation/tree_clock_tools/checked/check_across.py", "TREE-ACROSS"),
        requires=("L-T21",),
    ),
    "TREE-MEETING": Review(
        "a05aebf958a001c1d5966db946c80feba0f044967b4f321bc6c39930d25305cf",
        {
            **TREE_BRANCHES,
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "tests/test_tree_meeting.py": "0e156f47e2004609837d15243c4792ff89c306e82f58bc91b70ee3e3a53a8518",
            "research/uncomputation/tree_clock_tools/checked/Recover.v": "eb1b384862bba956bbc4cafcfb9cd4030dc80d9487579bcf79519593d98c9b0a",
            "research/uncomputation/tree_clock_tools/checked/Watch.v": "341f3dd305bcbf530f49d15062020c755851252076b06ea51dd755400443abf3",
            "research/uncomputation/tree_clock_tools/checked/Exchange.v": "b94245b180748ea749657b8dc64491732215c23d99187602cd2469f876e4a378",
            "research/uncomputation/tree_clock_tools/checked/Eleven.v": "ff1e12b8a428835528fe66618af980c5f3771de3743a6681ae795b93dcc0da63",
            "research/uncomputation/tree_clock_tools/checked/CleanSeven.v": "23197001ce6f4f738ba5848c5a8ca0d3fcdfcccea9e961f2ec159324953698ac",
            "research/uncomputation/tree_clock_tools/checked/Meeting.v": "c79f5303a3fe41ead897cf423ad6362f32d97b6f2c3c36ef356a9d34e2a4a42e",
            "research/uncomputation/tree_clock_tools/checked/SevenPrice.v": "a40570a70c1530baac3d95f2fe8cd17252a3f7c9ab5dd7199da496d2e63c8397",
            "research/uncomputation/tree_clock_tools/checked/Shared.v": "e6864b0f1858eb33e26d1a3e208a1446edd8632117588036fd9cc9f91b7e1aa5",
            "research/uncomputation/tree_clock_tools/checked/Combined.v": "bc9f79557676755b9e3f0b8c10da56f77485996175019a6cfbb50f171a14b9fb",
            "research/uncomputation/tree_clock_tools/checked/check_meeting.py": "400ce107e1e3ceda8d13846808c581b5d093695ed4788d36124e24db71ef7f37",
        },
        replay_tree_meeting,
        requires=("TREE-PHOTO", "TREE-NINE", "TREE-TEN", "TREE-ELEVEN", "TREE-ACROSS"),
    ),
    "L-60d": Review(
        "0d2c48a519899dccdf73846fe9797d6313b3b3105d74295d186ce8748a314169",
        {
            **WRITTEN,
            "research/frame/record_sources/README.md": "b8ff37fbd15e465fa55685eb89253e401c67c08bbfa00d8da09350adcef04e67",
            "research/frame/record_sources/passages.json": "808a525da24ce0a42050eb492afe171c02934b4a03a25d80e930cc7ae72dade7",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
            "tests/test_record_sources.py": "8ab2d08f5167a19f8162778b82a9ab4336918efff60acdb729277557e5e618e4",
        },
        replay_record_sources,
        requires=("L-64", "L-65", "X:thiele_machine_math_spec:spec:fee-bond-budget"),
    ),
    OUTCOME_LABEL: Review(
        "d25c6cc374ed6f4dbae9e74c0b9c72d26f7fb22bfc30bfd9f3817dcc576212dd",
        OUTCOME_EVIDENCE, BatchReplay(OUTCOME_CHECK, OUTCOME_LABEL),
    ),
    "L-85": Review(
        "4d7b49e72a6a03acffc104c0e61267589a2a557e4e9e3322edaaa5991d01ffdc",
        OUTCOME_EVIDENCE, BatchReplay(OUTCOME_CHECK, "L-85"),
        requires=("L-84b", OUTCOME_LABEL),
    ),
    "X:thiele_machine_math_spec:spec:cooling-test": Review(
        "310c29ad4b8dbb920e40c73695eff3a1c5071fea92e4d94ac328a7d4dd328ca4",
        {
            **WRITTEN,
            "research/frame/Cooling.lean": "b0fe072f4ce2ea4dd5cd8ea44c010d6cd7f0f89427492148219fcc6c3a1b016b",
            "research/frame/cooling.md": "3165b0d629bfbcf1d25a28050bfc66247d01303ec81f9c280dfbe3c3d51cbd4d",
            "research/frame/check_cooling.py": "9b741c368f4d0c2ee1f623d371f571c4a86359f029e2e8512d1b497b42a0dc90",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        BatchReplay("research/frame/check_cooling.py", "X:thiele_machine_math_spec:spec:cooling-test"),
        requires=(OUTCOME_LABEL,),
    ),
    "L-103": Review(
        "b44e58f803c30f4a554015206387b8eab5b93e796601837e3784badd9161479f",
        {
            **WRITTEN,
            "research/frame/Escape.lean": "d2215c7055a40230b1762943954cafb78a70ad56056638c7b396e782bcfac10d",
            "research/frame/record_sources/escape.md": "ac27e24618d55cb1aa730a654195ea216a47dad0defcad8f2721351b04e016e4",
            "research/frame/record_sources/escape.py": "5ab0022a6858f86b0c5820b8a9b0e8547fe66609256f9e6b9c366b835e3baea5",
            "research/frame/record_sources/escape.json": "8d68dad1905d4d88ae39439dbc286501509ac98b46a0143b90d198145bb958c4",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        BatchReplay("research/frame/record_sources/escape.py", "L-103"),
    ),
    "L-56b": Review(
        "56b96ec7b75cf23272b541d90ad23c10b5d1834e8d5208790de475153f13b163",
        {
            **WRITTEN,
            "research/frame/record_sources/cache.md": "ff6a7d2089caa8b4c2cba2a03da2be60ec237d94ede5b461acbac7c32f953280",
            "research/frame/record_sources/cache.py": "2f589824dd0e6a093497769b426bd5a4d408df8dd8575a39c7c5e1505d3a1b83",
            "research/frame/record_sources/cache.json": "14fd41b36fa5054d98d31b6481c70e59760d5b93bcb334039869c673166cc601",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
        },
        BatchReplay("research/frame/record_sources/cache.py", "L-56b"),
        requires=("L-55", "L-56", "L-57"),
    ),
    "L-63b": Review(
        "bd04246b3c446fb0fe0cc9fba14e5ad8b6521702dee2889cd98c2d9a3bd9df9a",
        {
            **WRITTEN,
            "research/frame/Revisions.lean": "d48477bd6e921ce2d27397459d4261a5e85ba4c0f07bbc85b45f37d0ffac18ed",
            "research/frame/record_sources/revisions.md": "c665c6daf2fc0425d82191c34bcd79dc838cef14548e9baa193ca89dceb8903d",
            "research/frame/record_sources/revisions.py": "ef43725cb421c0f2634862dab7e99c61ed40b2950316bc4361be09427e9ea3a5",
            "research/frame/record_sources/revisions.json": "3902d508e85fb6eaec0f6c609aae85140e7e9239c805365398d6afb313015e39",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
            "monograph/checks/lean/lean-toolchain": "26df5f74b79af0cd9e298b6583993699a54938d047ba1919428da80d3ae80c6e",
        },
        BatchReplay("research/frame/record_sources/revisions.py", "L-63b"),
    ),
    BOUNDED_LADDER: Review(
        "7ad10285e104dd63839e75443ad1b90804960f5415cf9dff1e8167a986b35a61",
        LADDER_EVIDENCE, BatchReplay(LADDER_CHECK, BOUNDED_LADDER),
    ),
    "L-63c": Review(
        "3961554255df8a3941a8309b751cb574cc76ba04995c7e15c04dccc4fe444f33",
        {**LADDER_EVIDENCE,
         "tests/test_hierarchy_sources.py": "29bf9c85cc7e137efe368dcada59edf9c4359bea8a93a8bf666dc54dbbb8ec9a"},
        replay_ladder_sources, requires=(BOUNDED_LADDER,),
    ),
    CREDITS: Review(
        "fa61f83dfabecc98b4844d9ec2bbfe7e1fb2c91c58e9fb4a196f2ad87c896d06",
        {
            **WRITTEN,
            "research/frame/Recurrence.lean": "cb2b4d7f2ae85bbdefe28fc47850a7ac493457dbc1179d365c077ecfc883b7db",
            "research/frame/record_sources/machines.md": "5115a9f1c817b804bc14c2736352ede3be17fad9a27aee6c8ee91b34986feb0c",
            "research/frame/record_sources/machines.py": "bd27ac39dba530c2f5b002465dbfb314485166b7334244c7f186668d1e4527a7",
            "research/frame/record_sources/machines.json": "7f7ea0d843e71594e9caf6288c7f87f01545a71470a8e70ae811ba4fcd4c1eec",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
            "tests/test_machine_sources.py": "3da5cb2cf38384957b5188c116b8286c3a1b96c2d17077bd718eba27b70bb734",
            "monograph/checks/lean/lake-manifest.json": "aaa8b340faf0af37e64120294bf217d7b83751b213ecf5fd92af4821ede788c6",
        },
        replay_credits,
        requires=CREDIT_CHECKS,
    ),
    "L-22": Review(
        "f6edff23a8cd4fd847440aba49e336b20569b86a6876683e2093acd518d0a4c2",
        {
            **WRITTEN,
            "research/frame/record_sources/deeds.md": "bd8cc8164d63718d3a75e498523c5ac28fc1e27401067291836520f535dc02d9",
            "research/frame/record_sources/deeds.py": "bcf0a7f81939e09eebd9bfcc323f1c9356b53ba1c45ed1b2fd18d34a7773b130",
            "research/frame/record_sources/deeds.json": "9ebba02e4be84d4abd5553990639147789e371956ffc952c699acca7a95ac392",
            "research/frame/record_sources/verify.py": "ab371d3e0b2306b53cf81d9ff6a54fc0bb5caac9e0564d850284d065cc9248b2",
            "tests/test_deed_sources.py": "151f4271c27b3a73f8f3bdbf0788f53751eb889d19495bb7d820f13efc7c497c",
        },
        replay_deed_sources,
    ),
    "TREE-REACH": Review(
        "a8d8a6165dcbcf907bafcaf5cfd3066a3d5dac6a777fe7e07ab2213131d4fda9",
        {
            **TREE_BRANCHES,
            "monograph/tree_seven.tex": "b239dc0d41626fe8b5200d35d4951b31821b03b751c98f98918b6da90fa247aa",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "tests/test_tree_exchange.py": "101a6d52e5188f76f874b9c482ba3cfc3c9161125c38fb7ec00fca77bea02705",
            "research/uncomputation/tree_clock_tools/checked/check_across.py": "6ddc04a3b1f26a3042f4d2f2db095f0d1e3afb7f99a1eba4c18b044d03c6a361",
            "research/uncomputation/tree_clock_tools/checked/Exchange.v": "b94245b180748ea749657b8dc64491732215c23d99187602cd2469f876e4a378",
            "research/uncomputation/tree_clock_tools/checked/Across.v": "ffa1cf02df36f57f8d805c6d9c8f5a2c29bc704ed35fb9436b0290ff0e87ffda",
            "research/uncomputation/tree_clock_tools/checked/ParentVisit.v": "c45d1b9b7b572b348e86e9e700bbe39ed492c627eedc7a83fd9c2370324d07db",
            "research/uncomputation/tree_clock_tools/checked/Meeting.v": "c79f5303a3fe41ead897cf423ad6362f32d97b6f2c3c36ef356a9d34e2a4a42e",
            "research/uncomputation/tree_clock_tools/checked/Divide.v": "cda84421174b19107f2335e54119cc2a030f88040f7cf3cef9663f2c54fd6253",
            "research/uncomputation/tree_clock_tools/checked/Ladder.v": "133a72457b325435531b3ce3fac8be1d6d26bcbbc973b323a0bc66d36908ae9c",
            "research/uncomputation/tree_clock_tools/checked/Savings.v": "49cfd5c2dd1f8c945113242751bfa96da143e945d9f5c47b9f1876b4553e1257",
        },
        BatchReplay("research/uncomputation/tree_clock_tools/checked/check_across.py", "TREE-REACH"),
        requires=("TREE-ACROSS",),
    ),
    "T35-ROOM": Review(
        "3696749b6633b4760037c03de4b932e098ff902c7a30b7e3c605bec3b9bdf33b",
        {
            "research/uncomputation/tree_clock_tools/checked/Formula.v": "1b33a63b08d0f06f6f9407a5009b95ecda2cc1213c19ccac6c94bb4cc17aab19",
            "research/uncomputation/tree_clock_tools/checked/formula_rows.py": "28d55b4dd83cbd0fde9fc723a01cf81c4e75d4b54ed5038a63d90efd92908682",
            "research/uncomputation/tree_clock_tools/checked/check_across.py": "6ddc04a3b1f26a3042f4d2f2db095f0d1e3afb7f99a1eba4c18b044d03c6a361",
            **TREE_BRANCHES,
            "monograph/tree_seven.tex": "b239dc0d41626fe8b5200d35d4951b31821b03b751c98f98918b6da90fa247aa",
            "research/uncomputation/tree-clock.md": "75ec6fa6e0e9c55f17b6ba8a6e7087b64e9db6890ce5c76c7f4492731b52b1b1",
            "research/papers/review-map.md": "a6640911f519676210d0e604bf7c56bf1407a94a060a0d77e2240b135047208c",
            "tests/test_tree_meeting.py": "0e156f47e2004609837d15243c4792ff89c306e82f58bc91b70ee3e3a53a8518",
            "tests/test_tree_seven.py": "4e09cf652097458a5b6b60d40269f86115538dfd5b91c3df3154cfdc18971d62",
            "tests/test_threshold_reports.py": "dd128ac84e99ae3361e90aae830f611ac2a54fd420db05f56b1f2e228ac0b43f",
            "tests/test_paper_tables.py": "5a4d6abcf2b553fe2a13a39ee4183bc0b5ae20ec51cc514ac74e1435484bd58e",
            "research/uncomputation/tree_clock_tools/checked/Small.v": "5c77389bd16d8ae2c14dfa66da1e77e10e0ee5b67d3fb023af38fa17bba3ebe3",
            "research/uncomputation/tree_clock_tools/checked/Both.v": "c4448fea7ce56c787950ec41421e7095341423db22d10f4b5cc4637e4ded9cda",
            "research/uncomputation/tree_clock_tools/checked/Eleven.v": "ff1e12b8a428835528fe66618af980c5f3771de3743a6681ae795b93dcc0da63",
            "research/uncomputation/tree_clock_tools/checked/CleanSeven.v": "23197001ce6f4f738ba5848c5a8ca0d3fcdfcccea9e961f2ec159324953698ac",
            "research/uncomputation/tree_clock_tools/checked/Savings.v": "49cfd5c2dd1f8c945113242751bfa96da143e945d9f5c47b9f1876b4553e1257",
            "research/uncomputation/tree_clock_tools/checked/Divide.v": "cda84421174b19107f2335e54119cc2a030f88040f7cf3cef9663f2c54fd6253",
            "research/uncomputation/tree_clock_tools/checked/Converse.v": "8cb4cf6b3f0e32d7b4013fb4b8066a0fb7a99d9d967f12f21765a49a2b653470",
            "research/uncomputation/tree_clock_tools/checked/Printed.v": "00fa2386050fd902647f616bc92c792b55a8b1e99961379fd23d29870fc316ec",
        },
        BatchReplay("research/uncomputation/tree_clock_tools/checked/check_across.py", "T35-ROOM"),
        requires=("TREE-REACH", "TREE-MEETING", "TREE-SEVEN", "TREE-ACROSS", "TREE-MERGE", "TREE-FILL", "TREE-CARDS", "TREE-PLAN", "X:room_time_erasure:thm:thresholds",),
    ),
    TREE_SPACE: Review(
        "9b8bb66c873f67e79a71e12b4c179c7035a44618bac2d79e6a9cc9a1821f8bff",
        {k: v for k, v in STOCK_EVIDENCE.items() if k != "research/frame/TreeTimes.v"},
        BatchReplay(STOCK_REPLAY, TREE_SPACE),
        requires=("L-T20", "L-T21", "TREE-PREFIX"),
    ),
    TREE_TIME: Review(
        "e11d1ad7f2f2ceb29d217443e4ee549b23feac6fab457f9a3d1476b55d7273a5",
        STOCK_EVIDENCE,
        BatchReplay(STOCK_REPLAY, TREE_TIME),
        requires=(TREE_SPACE, "L-T25", "L-T25b", "TREE-PREFIX"),
    ),
    # The reading of the polynomial bound: both papers by digest and page,
    # the summed recurrence, the Lean bound elsewhere, the searched clocks
    # and the Coq play bound 3^(h-6)(2375+h). The exact clocks through
    # height six come from T35-ROOM; the floors from the any-graph count.
    "X:thiele_machine_math_spec:spec:tree-poly-reading": Review(
        "993cb58a3137f57b41e5051d25806a78906ed15a3c3584d488f8ed3c8dbc9064",
        {
            **STOCK_EVIDENCE,
            "research/frame/check_tree_reading.py": "26d64384d0357c92ed753c4af93586e7b7d47b2bec3f69e738798ed7b053f395",
            "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "tests/test_paper_clocks.py": "848f1d6181678e027358de9bdb336edfcc8cb855fc9284b178f06adb39ff8410",
        },
        BatchReplay("research/frame/check_tree_reading.py", "X:thiele_machine_math_spec:spec:tree-poly-reading"),
        requires=(TREE_TIME, TREE_SPACE, "T35-ROOM", "X:thiele_machine_math_spec:spec:anygraph"),
    ),
    # The two floors, the small-tree clocks and the split of (v) in the
    # least room at every height. The clock at height 133 is not claimed.
    # The first visits in eleven and twelve places are attained by checked
    # plays; their minimality rests on search after T35-DIST was withdrawn.
    "L-T35": Review(
        "2f47b81f9261c8488dcdcf91eec411dcacb617075f8e967f29df321b2fd2e3cf",
        {
            **WRITTEN,
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/formula_rows.py": "28d55b4dd83cbd0fde9fc723a01cf81c4e75d4b54ed5038a63d90efd92908682",
            "research/frame/check_tree_floors.py": "38ff4634c1f3bfa3dc869f8178c05edc1eeebaed2a2b0ba686f027f8ebaa7a84",
            "research/uncomputation/tree_clock_tools/checked/check_across.py": "6ddc04a3b1f26a3042f4d2f2db095f0d1e3afb7f99a1eba4c18b044d03c6a361",
            "research/uncomputation/tree_clock_tools/checked/Divide.v": "cda84421174b19107f2335e54119cc2a030f88040f7cf3cef9663f2c54fd6253",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
        },
        BatchReplay("research/frame/check_tree_floors.py", "L-T35"),
        requires=("T35-ROOM", "TREE-CARDS", "TREE-NINE", "TREE-TEN", "TREE-ELEVEN", "TREE-TWELVE",
                  TREE_SPACE, "X:thiele_machine_math_spec:spec:anygraph"),
    ),
    "X:thiele_machine_math_spec:spec:tree-floors": Review(
        "2d7abd982c0ad4746ab590fca90f89380197142c67a2df09613763dcf88c3fc3",
        {
            **WRITTEN,
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "research/uncomputation/tree_clock_tools/checked/formula_rows.py": "28d55b4dd83cbd0fde9fc723a01cf81c4e75d4b54ed5038a63d90efd92908682",
            "research/frame/check_tree_floors.py": "38ff4634c1f3bfa3dc869f8178c05edc1eeebaed2a2b0ba686f027f8ebaa7a84",
            "research/uncomputation/tree_clock_tools/checked/check_across.py": "6ddc04a3b1f26a3042f4d2f2db095f0d1e3afb7f99a1eba4c18b044d03c6a361",
            "research/uncomputation/tree_clock_tools/checked/Divide.v": "cda84421174b19107f2335e54119cc2a030f88040f7cf3cef9663f2c54fd6253",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
        },
        BatchReplay("research/frame/check_tree_floors.py", "X:thiele_machine_math_spec:spec:tree-floors"),
        requires=("T35-ROOM", "TREE-CARDS", "TREE-NINE", "TREE-TEN", "TREE-ELEVEN", "TREE-TWELVE",
                  TREE_SPACE, "X:thiele_machine_math_spec:spec:anygraph"),
    ),
    # The searches behind the chapter's numbers: the check beside the
    # chapter and the full labelled grid census for the height-six tables.
    "X:thiele_machine_math_spec:spec:wide-numbers": Review(
        "8d8e863a1be5bf4dc02b90ec55eed5071e8cedc44173b64ce81ac13ea34fedd8",
        {
            **WRITTEN,
            "research/frame/check_wide_numbers.py": "dda79817e61c08fef9583f647bd19e76ab6f7f290252190fd58ca2a220c24464",
            "monograph/checks/ch22_wide.py": "247bc9d562faa3bc1623f82ba1cc50bd9c9c96131c76a19f4528534c0d3bd242",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "research/uncomputation/decomposition/graphs/grid_clock.py": "db017f53c5b54621772a0be549c565c42f9198280e8c58646bb1a54a7593db1e",
            "research/uncomputation/decomposition/graphs/grid_clock.cpp": "b3ea7915e308ab390a96b27361a88945caf04a716b075bf890ce87cff0ea3a48",
            "research/uncomputation/decomposition/graphs/grid_counts.txt": "dd2246cab1861355e9da47be37a302c62dbbbf0f40e0c97abd8a7c494b1d51c0",
            "research/uncomputation/decomposition/graphs/grid_clock.md": "7015d3149301b093368f01ee2c3b222096b0fa382fa0331065dcfe4b835eb96f",
            "tests/test_grid_clocks.py": "0a225f67b068cf6fc5a5273f6b246613a7003187bce48f4147de41c719dab4e5",
        },
        BatchReplay("research/frame/check_wide_numbers.py", "X:thiele_machine_math_spec:spec:wide-numbers"),
        requires=(TREE_SPACE, TREE_TIME, "T35-ROOM", "X:thiele_machine_math_spec:spec:anygraph",
                  "X:thiele_machine_math_spec:spec:wide"),
    ),
    "L-T30c": Review(
        "7a6263512cd9205486bca6c5e9ab64911eb45a10c4b9fdb63363dd995502ef5b",
        {
            **WRITTEN,
            "monograph/overlap_clock.tex": "62fa00e6cee7a5af3e5e9dcbc5d5700323d157293e40329424a73d7eb879aae4",
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_mixexact.v": "744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "research/frame/Overlap.v": "e114f6168990a5f8b7034719a83e02e8738c57721a0525458910ed581ce2f39d",
            "research/frame/OverlapRate.lean": "0a594c3a885d1b52a41bc8bfe6d44ebed59b840c04cd02128b5cc266868da364",
            "research/frame/overlap.md": "afbd84f62b8bb85a94295ea6ea44464b75f5eb9be239b927c87246e71d1938a0",
            "research/frame/check_overlap.py": "389c7f7fca6d7e54e7e5c1e96deb8d62c7af73122e82264cacb7e0599dbf402d",
            "research/frame/overlap_clock.cpp": "56a49e92253c803695eeb4fdd6ed56ab3dd99e571ca69511ab90bfef9bbc72d0",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "tests/test_overlap_clock.py": "d43dd48cfcb2ad3f04e946cd6fd2e122c274fe6d729c0d34432d55f464570cf6",
        },
        replay_clean_overlap, requires=("L-T18", "L-T30", "L-T30b"),
    ),
    "PAPER-CLOCKS": Review(
        "dd9f907c26bb9c6298a53708c58859899dab2d7c45b5017645a00908624da3e5",
        {
            **WRITTEN,
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_tree_floors.v": "2599d58d7119f8b8617035878b4546a8ea46205315a6cb69a474b27666e7a09a",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "research/uncomputation/tree_clock_tools/checked/Fast.v": "84c2e1117e19111e04a7892f53cae8e033712c0c55dda9947d5c159c206a2d48",
            "research/uncomputation/tree_clock_tools/checked/FirstRows.v": "651f6bd540e6d002eb614d21d7cac2ad9f2ca420b49a4ffc77da8bc04e78ce69",
            "research/uncomputation/tree_clock_tools/checked/Five.v": "401a8d4d0d910cd34ac93980b59101b72674347bccd927b84fb24a0dbff7e210",
            "research/uncomputation/tree_clock_tools/checked/Fold.v": "aa67bb1c26ee22d9e76d8983118bd0c5dc05950879500c91123576be264cbaac",
            "research/uncomputation/tree_clock_tools/checked/TreeView.v": "6c5e680d6776a137ea74c59969a451b4dc570964945634dfe5014cd13563d15f",
            "research/uncomputation/tree_clock_tools/checked/certification.py": "979e8db47999930437d1b62a3cb4cde885760282a8227cc24331382330caea67",
            "research/uncomputation/tree_clock_tools/checked/check_first_rows.py": "909c924aa1ad3c933d5f1f0b6a40ecd885a596140f7ecda8b657ce30753365b8",
            "research/uncomputation/tree_clock_tools/checked/check_ten.py": "a0fae34ff68c389d0fc9d4c05ee4ec71eda9728b096058289780b5f6a4c43393",
            "research/uncomputation/tree_clock_tools/checked/large_sides.py": "598cbd0fffb9309d3f03474b458c85e191eca72337418c028e19a0fd43ac8f25",
            "research/uncomputation/tree_clock_tools/checked/make_bounds.py": "4d06e23629ffc61253a095875ee8b3379778acfc2e1b2dafedd57a83acaf69d0",
            "tests/test_paper_clocks.py": "848f1d6181678e027358de9bdb336edfcc8cb855fc9284b178f06adb39ff8410",
            "tests/test_paper_tables.py": "5a4d6abcf2b553fe2a13a39ee4183bc0b5ae20ec51cc514ac74e1435484bd58e",
        },
        replay_paper_clocks, requires=("TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-TEN"),
    ),
    "RATE-LIMIT": Review(
        "b5c1fce45740cdf5f55e7d43d0158769ba6a707ab688cc052d33cc09f328aabf",
        {
            **SIGN_EVIDENCE,
            "research/frame/FiveWires.lean": "979caa97cdfc2696193767c56bdb4a8512c7856c68282be6ced15278c109d95f",
            "research/frame/EchoLimits.lean": "03e86de5a109ff8977e21affbfbd581afe72fbf50b6addc3fdef3b1b248bb673",
            "research/frame/WeakRate.lean": "d9f39c30c540d4540702dfaf0062b11b0b1e9f3912dcd671c68093acf104d47e",
            "research/frame/check_weak_rate.py": "23eaab9a7acfd6718c47cc66fd0e801ab9768d47a3f7e4c24a5bc26683888f77",
            "research/frame/collective_rate.py": "51d3a592ff5b8c0231e1a407afbd453494228d97320c78d247894deb2104a7ca",
            "research/frame/weak_rate.md": "b9958b52058b574c0fd6bee8d1aaeab75dab980645cb528bd5f299af4ea18ad0",
            "tests/test_weak_rate.py": "237cf37d29037caa1855eb70554abadaf775693423db5e0ebfb7c283428b350e",
        },
        BatchReplay("research/frame/check_read.py", "RATE-LIMIT"), requires=("L-91s", "L-91t"),
    ),
    "ECHO-FIVE": Review(
        "c4b94adcbf0f44f1173d2d744dbb7e47b45a3df5d9b1505059ec1581d452c532",
        {
            **SIGN_EVIDENCE,
            "research/frame/FiveWires.lean": "979caa97cdfc2696193767c56bdb4a8512c7856c68282be6ced15278c109d95f",
            "research/frame/EchoLimits.lean": "03e86de5a109ff8977e21affbfbd581afe72fbf50b6addc3fdef3b1b248bb673",
            "research/frame/WeakRate.lean": "d9f39c30c540d4540702dfaf0062b11b0b1e9f3912dcd671c68093acf104d47e",
            "research/frame/check_weak_rate.py": "23eaab9a7acfd6718c47cc66fd0e801ab9768d47a3f7e4c24a5bc26683888f77",
            "research/frame/collective_rate.py": "51d3a592ff5b8c0231e1a407afbd453494228d97320c78d247894deb2104a7ca",
            "research/frame/weak_rate.md": "b9958b52058b574c0fd6bee8d1aaeab75dab980645cb528bd5f299af4ea18ad0",
            "tests/test_weak_rate.py": "237cf37d29037caa1855eb70554abadaf775693423db5e0ebfb7c283428b350e",
        },
        BatchReplay("research/frame/check_read.py", "ECHO-FIVE"), requires=("L-91q", "SYNTHESIS"),
    ),
    "MARK-ONE": Review(
        "c49399c157694cb108be6da147af07e208527b1064c8bf330678ae5ae41cc18a",
        {
            **WRITTEN,
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "monograph/separate_jobs.tex": "1db1e0bc59dbb77f192e617d4136dbce6a72a7cb1c17486cfbbaaa7d9f8a2def",
            "research/uncomputation/tree_marks/FirstSplit.v": "2d8714b383f20b677400967d6047cf0d23d057a84d3077864245762eb5fa9f77",
            "research/uncomputation/tree_marks/Frontier.v": "6cb89edc03e9948922cd642120d565871aadeae54c460ebe9fb4556daf4e4728",
            "tests/test_one_more_mark.py": "4f055e82562a143a4adca1822bc07c06c3b8dc105a2e0a3b6a1c2a513e275b53",
        },
        replay_mark_one, requires=("MARK-SPLIT",),
    ),
    "JOINT-TEST": Review(
        "c91df8227dadeafcc0ccabfdd286cb8ac91dfb9d88429ef7927efd8b9d8f84aa",
        {
            **WRITTEN,
            "research/frame/JointFloor.lean": "a1d36eb109e1446077a63def921bc38afc2359171966c128671e3825a44ed67f",
            "research/frame/check_joint_floor.py": "1cc026c19fffdb65022c7618810d23953896c8acc2239c08176fae0bc816d1bc",
            "research/frame/check_two_budgets.py": "2e9511b18426cc23c257dcd50b9fc8cba2262734d39531798395b3426c98707e",
            "research/papers/sealed_dephasing.tex": "6d40fb02da074664901bc95724e81a75164218e9424f1e8446d0e87a557cf77c",
            "tests/test_joint_floor.py": "065af00a12ec56c22b8c79745129fd4ad02b8e0852729af58f0048befeff5ddd",
            "tests/test_sealed_paper.py": "8d5b203d16af400092c79a181d48ef288bae8c127782455cc7a6c57ac6e58ea3",
        },
        replay_joint_test, requires=("MEMORY", PAPER_SITE, PAPER_RESERVE,),
    ),
    "PAPERS": Review(
        "1bd382fc4d6c22ed656c2fd81391cca827ca92c7ab1b4ce5200f15179f4d5f3b",
        {
            **WRITTEN,
            "research/papers/Crosswalk.v": "5fbb813cef22accdecf786edb7977c023ac23cb664faa6d48e3b3bd34c346712",
            "research/papers/review-map.md": "a6640911f519676210d0e604bf7c56bf1407a94a060a0d77e2240b135047208c",
            "research/papers/room_time_erasure.tex": "01e0b4c4ea183cb2d2a1bb228422078bd682bb0e8f536f7d87b9646744f3989c",
            "research/papers/sealed_dephasing.tex": "6d40fb02da074664901bc95724e81a75164218e9424f1e8446d0e87a557cf77c",
            "research/papers/source-check.md": "cd0eeb5c7cf2bef9d4c53047f6f3fecd19a0e50a04ab89cec896ce34fcf96c0d",
            "scripts/paper_scope.py": "a71a4504e06877f4a607d22cb6c8ebd64c4ddd06a18a3034f5ddd3c278566e00",
            "tests/test_joint_floor.py": "065af00a12ec56c22b8c79745129fd4ad02b8e0852729af58f0048befeff5ddd",
            "tests/test_paper_clocks.py": "848f1d6181678e027358de9bdb336edfcc8cb855fc9284b178f06adb39ff8410",
            "tests/test_paper_scope.py": "18033bd6c6c132ced5b402f14449641fda092c2cac1aad8b54dd79184c9068bc",
            "tests/test_paper_tables.py": "5a4d6abcf2b553fe2a13a39ee4183bc0b5ae20ec51cc514ac74e1435484bd58e",
            "tests/test_sealed_paper.py": "8d5b203d16af400092c79a181d48ef288bae8c127782455cc7a6c57ac6e58ea3",
            "tests/test_threshold_reports.py": "dd128ac84e99ae3361e90aae830f611ac2a54fd420db05f56b1f2e228ac0b43f",
        },
        replay_paper_scope, requires=(
            "JOINT-TEST",
            "L-91b",
            "L-92b",
            "L-92c",
            "L-T14",
            "L-T18",
            "L-T22",
            "L-T25",
            "L-T25b",
            "L-T26",
            "L-T27",
            "L-T29",
            "L-T30",
            "L-T30b",
            "L-T30c",
            "L-T31",
            "L-T31b",
            "L-T33",
            "L-T34",
            "MEMORY",
            "PAPER-CLOCKS",
            "RETURN-44",
            "RETURN-69",
            "RETURN-BASE",
            "SCAN",
            "T26-FULL",
            "T35-ROOM",
            "TREE-ACROSS",
            "TREE-BRANCHES",
            "TREE-CARDS",
            "TREE-ELEVEN",
            "TREE-FILL",
            "TREE-MERGE",
            "TREE-NINE",
            "TREE-PHOTO",
            "TREE-PLAN",
            "TREE-RANKS",
            "TREE-REACH",
            "TREE-ROUTES",
            "TREE-SEVEN",
            "TREE-SPARE",
            "TREE-TEN",
            "TREE-TWELVE",
            "X:room_time_erasure:spec:cut",
            "X:room_time_erasure:spec:lone",
            "X:room_time_erasure:spec:prices",
            "X:room_time_erasure:spec:recipe",
            "X:room_time_erasure:spec:timelaw",
            "X:room_time_erasure:thm:floors",
            "X:room_time_erasure:thm:thresholds",
            "X:sealed_dephasing:last-layer",
            "X:sealed_dephasing:one",
            "X:sealed_dephasing:theorem",
            "X:thiele_machine_math_spec:spec:dephasing",
            "X:thiele_machine_math_spec:spec:dephasing-rate",
            "X:thiele_machine_math_spec:spec:last-layer",
            "X:thiele_machine_math_spec:spec:last-penny",
            "X:thiele_machine_math_spec:spec:last-penny-reading",
            "X:thiele_machine_math_spec:spec:mixing-clock",
            "X:thiele_machine_math_spec:spec:mixing-exact",
            "X:thiele_machine_math_spec:spec:mixing-wall",
            "X:thiele_machine_math_spec:spec:or-stream",
            "X:thiele_machine_math_spec:spec:or-stream-reading",
            "X:thiele_machine_math_spec:spec:reset-wire",
            "X:thiele_machine_math_spec:spec:tree-poly",
            "X:thiele_machine_math_spec:spec:wide-room",
        ),
    ),
    "MIX-RANGE": Review(
        "bc83cf03652e5cba8ee7b536139edbbabfd00744f927feb64ebcd938d33fb8af",
        {
            **WRITTEN,
            "coq/kernel/nfi/UniversalCertificationCost.v": "77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf",
            "monograph/checks/ch22_mixexact.v": "744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151",
            "monograph/checks/ch22_toll.v": "1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f",
            "research/frame/BinRate.lean": "3452cbcc62b5d52db21ba50728488672ed0ce9f90435285b0ebd2d7e41840d04",
            "research/frame/Bins.v": "289c32443e43cdf6b109c4f68545819a5665470840c480f68c575de42ec974d8",
            "research/frame/Overlap.v": "e114f6168990a5f8b7034719a83e02e8738c57721a0525458910ed581ce2f39d",
            "research/frame/OverlapRate.lean": "0a594c3a885d1b52a41bc8bfe6d44ebed59b840c04cd02128b5cc266868da364",
            "research/frame/bins.md": "81956fb869989ae1a15269a85130ac7c6ac7551c2a79859197f55de5496dbe42",
            "research/frame/check_bins.py": "b98bbe87d09c6c6d029ce43990d9a7c093ad2d1b2ac3a9688e902db7578f0d6d",
            "research/frame/check_overlap.py": "389c7f7fca6d7e54e7e5c1e96deb8d62c7af73122e82264cacb7e0599dbf402d",
            "research/frame/overlap.md": "afbd84f62b8bb85a94295ea6ea44464b75f5eb9be239b927c87246e71d1938a0",
            "tests/test_bin_cuts.py": "e19bf7480bcebc332c080aea815f242d61fd94c2509fecbb31e0cbb2a3916cd7",
        },
        replay_bin_range, requires=("L-T30c",),
    ),
    "L-T24": Review(
        "51554f3d89ed9f0eef821d1d889f86b592a5a371cf1a266227248d2a25ec9ab1",
        {
            **WRITTEN,
            "research/papers/reviews/pebbling_hardness/README.md": "276bd04247003d7c0e0c4e07bd40035352ac06d3d79f4874f0cc3ab979493a96",
            "research/papers/reviews/pebbling_hardness/passages.json": "f97c6e391cfa21fa3bf09b1d60b1b9ee754c01e87560457e79dbd62d52a6bf44",
            "research/papers/reviews/pebbling_hardness/verify.py": "439a28ddb21ee9ecd1b0e90f923d3af83c84811b8145c2560e73e3cfbe52cb15",
            "tests/test_pebbling_hardness_review.py": "bf9dda9f41d2596d6f762e322600e756d05dc782d844a1dddd63488beccbc5e4",
            "monograph/visit_decision.tex": "357d65400821b689401259c36a731e87dffdeaf58a8526c52d3d3d745fea1c3d",
            "research/frame/VisitReduction.lean": "f255e71353382694053f6e440ed2145672b835023094ce6814c35986534a6978",
            "research/frame/check_visit_reduction.py": "706459cfd830543553c801b88abc03d28f5a3e8c7a7f7e66b95d831f4996e3a5",
            "research/frame/visit_reduction.md": "e94c8a3ed9b368ab921e1e24e4fa50db402465b8a2183ea10b24582c4ce44e2a",
            "tests/test_visit_reduction.py": "d8efc39c3416b62e03682cbcdab2a52af5e9086732f99f9b0e16b752c8f50f43",
        },
        partial(replay_hardness, "L-T24"),
    ),
    SPEC_HARD: Review(
        "826dd2514223e2831cca685af639d3931af330a5730517359faf1344aedfac61",
        {
            **WRITTEN,
            "research/papers/reviews/pebbling_hardness/README.md": "276bd04247003d7c0e0c4e07bd40035352ac06d3d79f4874f0cc3ab979493a96",
            "research/papers/reviews/pebbling_hardness/passages.json": "f97c6e391cfa21fa3bf09b1d60b1b9ee754c01e87560457e79dbd62d52a6bf44",
            "research/papers/reviews/pebbling_hardness/verify.py": "439a28ddb21ee9ecd1b0e90f923d3af83c84811b8145c2560e73e3cfbe52cb15",
            "tests/test_pebbling_hardness_review.py": "bf9dda9f41d2596d6f762e322600e756d05dc782d844a1dddd63488beccbc5e4",
            "monograph/visit_decision.tex": "357d65400821b689401259c36a731e87dffdeaf58a8526c52d3d3d745fea1c3d",
            "research/frame/VisitReduction.lean": "f255e71353382694053f6e440ed2145672b835023094ce6814c35986534a6978",
            "research/frame/check_visit_reduction.py": "706459cfd830543553c801b88abc03d28f5a3e8c7a7f7e66b95d831f4996e3a5",
            "research/frame/visit_reduction.md": "e94c8a3ed9b368ab921e1e24e4fa50db402465b8a2183ea10b24582c4ce44e2a",
            "tests/test_visit_reduction.py": "d8efc39c3416b62e03682cbcdab2a52af5e9086732f99f9b0e16b752c8f50f43",
        },
        partial(replay_hardness, SPEC_HARD), requires=("L-T24",),
    ),
    "L-108a": Review(
        "890346c795bdcf68a2e77571570c53ed8d1e0cd494d2edb0127a30713c84a4ed",
        {
            **WRITTEN,
            "research/papers/reviews/collapse_models/README.md": "792c882a456dfa19edbe1dc6f034706427832592a9f0e98a15b21a44a55484b6",
            "research/papers/reviews/collapse_models/passages.json": "0d516e338a5a0fc5163c60a1f3c9010fb5a5d131588cce7d412a359ff22a48f8",
            "research/papers/reviews/collapse_models/verify.py": "e04bbe770545d2bf4e04f559c60935e065b05f4c3e6a4c694341e503c56d216b",
            "tests/test_collapse_models_review.py": "8c52ff1a46c802c83df86c7b1338686668cb28b56a6d30f2d57fec0adc4cd5d8",
            "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
        },
        partial(replay_collapse, "L-108a"), requires=("L-108",),
    ),
    "L-108b": Review(
        "1e2d8aa2d5dad43c368836c3648e0d7568fba4bc907ca9b9e1bb7b00671dd33f",
        {
            **WRITTEN,
            "research/papers/reviews/collapse_models/README.md": "792c882a456dfa19edbe1dc6f034706427832592a9f0e98a15b21a44a55484b6",
            "research/papers/reviews/collapse_models/passages.json": "0d516e338a5a0fc5163c60a1f3c9010fb5a5d131588cce7d412a359ff22a48f8",
            "research/papers/reviews/collapse_models/verify.py": "e04bbe770545d2bf4e04f559c60935e065b05f4c3e6a4c694341e503c56d216b",
            "tests/test_collapse_models_review.py": "8c52ff1a46c802c83df86c7b1338686668cb28b56a6d30f2d57fec0adc4cd5d8",
            "monograph/checks/ch21_keeping.py": "8775a119deea67efde22c105b1dca653c35bb9b9705ed3378f2816aea5fe2f10",
        },
        partial(replay_collapse, "L-108b"), requires=("L-108",),
    ),
    "L-73g": Review(
        "800091c4fd5af10242913d8efbe8115db7b9114f51b372fcd5c9a3068a5d6f9e",
        {
            **WRITTEN,
            "research/papers/reviews/reset_experiments/README.md": "f4e4704b700c6ffa5cca232aa957fc4ec805d74789648218a21a427e3eb3adc7",
            "research/papers/reviews/reset_experiments/passages.json": "c9dd96a6b6294f2dae1f09102f48ffb44ea6137c0226ff8f497ca3d4ce0effda",
            "research/papers/reviews/reset_experiments/verify.py": "21f8123e1f697ad29a7c3bd9440299ff3109506b43c88588c5fee9934d5e87a1",
            "tests/test_reset_experiments_review.py": "821d5c1a88709a7df05170be770d78f6e9b5db5bf9d2832649b22410686c1db0",
            "monograph/checks/ch20_heat.py": "c7e2a298d0f044dd9601471668531df110ee49d161a6edd27761f636b804f4f8",
        },
        replay_reset_reports,
    ),
    "L-3a": Review(
        "f90295934ef2a6a70d859fd2c81852f86e9c9eaaca99379300aadd258246e3ab",
        {
            **WRITTEN,
            "research/papers/reviews/machine_models/README.md": "17cfeddfc3877c7749dc8345ec6835e2336ca944eb7a12d5b9d5378bfb5d4a0a",
            "research/papers/reviews/machine_models/passages.json": "ab424ea539ec030c69bbd3732ed034a7eb98c30061acc17dbb2c5ddbbf134ab3",
            "research/papers/reviews/machine_models/verify.py": "4fa2702fb54d49267b757b9e5d2397a3e908f4e789df3182876ba51961e117aa",
            "tests/test_machine_models_review.py": "1919af56a52b22e83cbed2884340a6f3570a7e25e4f75eb994bc220fd217ed5d",
        },
        replay_machine_models,
    ),
    "L-116b": Review(
        "74890a2b56c3324059e0a92731cc98d2e9db256264168479447dd11ed633d87e",
        {
            **WRITTEN,
            "research/papers/reviews/row_116b/README.md": "c5fb52fdbb967cec0862f73469326f78adf4edad2b9a4945878f72a3bfe4bc31",
            "research/papers/reviews/row_116b/passages.json": "42269382b7af1b2581314d39fd1f24e12091419feb9e1b14d5218feadc29f6a6",
            "research/papers/reviews/row_116b/verify.py": "d9514cd3d91120f5b1ea3fd0488532ec0c87bc18b8ed4bfbe1e605a06e3272be",
            "tests/test_row_116b_review.py": "29434b9d9df7b9d0e0ac3f5d5a6b0029a893c425f6b49903b27e4473503b18e4",
        },
        replay_wipe_sources,
    ),
    SPEC_FOLLOWS: Review(
        "35b9628a7ef64bc447402eaa2f6e71c2a40e284c7fda9675d0c329278243178d",
        {
            **WRITTEN,
            "research/frame/ThesisConsequences.v": "764726df87088a335ec207acd4e45c808158dc0854b473d401c38e9d68328341",
            "research/frame/ThesisConsequences.lean": "333cb796c63d52f14bf5afe7ab5812ed3283541c78019ad40273419dd133a44d",
            "research/frame/check_thesis_consequences.py": "022dfa4d2849beee86d090ea8162b20d5f20da36eb362661a6d1a6884d6d8189",
            "research/frame/lean_output.py": "68362e76d42d9c56ecff3c46d2b073f73d07b1d8ac0b4e5b08b0590ae158b61d",
            "research/frame/thesis_consequences.md": "419eaa16e85d6888502f74a3432e88a27678bf6b0c6784713c627d7eb70a7a08",
            "tests/test_thesis_consequences.py": "72afe2f951df11cf6357ecc2862e51785af5069989af48d19dc810fb156d0928",
            "research/papers/reviews/collapse_models/README.md": "792c882a456dfa19edbe1dc6f034706427832592a9f0e98a15b21a44a55484b6",
            "research/papers/reviews/collapse_models/passages.json": "0d516e338a5a0fc5163c60a1f3c9010fb5a5d131588cce7d412a359ff22a48f8",
            "research/papers/reviews/collapse_models/verify.py": "e04bbe770545d2bf4e04f559c60935e065b05f4c3e6a4c694341e503c56d216b",
        },
        replay_thesis_consequences,
        requires=tuple("X:thiele_machine_math_spec:spec:" + name for name in
                       ("noisy", "quantum", "outside-room", "thermal-floor", "cooling-test")) + ("L-108b",),
    ),
    "COVERAGE": Review(
        "4c05701d95f39a9c282775a633e777fc09d456c4cd46fcb711bd758f6d42cb6e",
        {**WRITTEN, **COVERAGE_EVIDENCE, **COVERAGE_RECORDS},
        BatchReplay("research/frame/check_coverage.py", "COVERAGE"),
    ),
    "SOURCES": Review(
        "771445a153e3e5fea41fb3aa8584cf7418528e044333725033cb31f8a70d4084",
        {**WRITTEN, **SOURCES_EVIDENCE},
        BatchReplay("research/papers/sources/verify.py", "SOURCES"),
    ),
}



# The root program: each check prints one line on success, and the tests
# compare an independent model and reject weakened sources.
BASE_CHECKS = {
    "closed": (("-m", "research.frame.check_closed"),
               "Closed: 7 results closed under the global context; coqchk passed."),
    "forced": (("-m", "research.frame.check_forced"),
               "Forced: 23 results closed under the global context; coqchk passed."),
    "noisy": (("-m", "research.frame.check_closed_noisy"),
              "ClosedNoisy: 5 results replay with the standard library's axioms only; coqchk passed."),
    "root": (("-m", "research.frame.check_root"),
             "Root: 11 results closed under the global context; coqchk passed."),
    "premises": (("-m", "research.frame.check_root_premises"),
                 "RootPremises: 3 results closed under the global context; coqchk passed."),
    "machine": (("-m", "research.frame.check_machine"),
                "The machine's definition matches the kernel clause by clause and the root theorem holds in Lean."),
    "strip": (("-m", "research.frame.check_root_strip"),
              "RootStrip: 13 results closed under the global context; coqchk passed."),
    "graph_all": (("-m", "research.frame.check_root_graph", "--all"),
                  "RootTreeAll: tree run prices closed under the global context through height 133; coqchk passed."),
    "tree_room": (("-m", "research.frame.check_root_tree_room"),
                  "RootTreeRoom: 3 results closed under the global context; coqchk passed."),
    "mix": (("-m", "research.frame.check_root_mix"),
            "RootMix: 17 results closed under the global context; coqchk passed."),
    "strip_price": (("-m", "research.frame.check_strip_price"),
                    "StripPrice: 11 results closed under the global context; coqchk passed."),
    "graph_price": (("-m", "research.frame.check_graph_price"),
                    "GraphPrice: 5 results closed under the global context; coqchk passed."),
    "mix_price": (("-m", "research.frame.check_mix_price"),
                  "MixPrice: 3 results closed under the global context; coqchk passed."),
    "kept": (("-m", "research.uncomputation.algebraic.check_kept"),
             "Kept: both programs are members; five results on the standard axioms only."),
}


def replay_base(key: str, checks: tuple[str, ...], tests: tuple[str, ...], root: Path,
                batch=None) -> str:
    if batch is None:
        batch = {}
    for name in checks:
        command, expected = BASE_CHECKS[name]
        if name not in batch:
            done = subprocess.run([sys.executable, *command], cwd=root, check=True,
                                  text=True, stdout=subprocess.PIPE)
            batch[name] = set(done.stdout.splitlines())
        if expected not in batch[name]:
            raise ValueError(f"{key}: {name} did not report {expected!r}")
        print(expected, flush=True)
    cases = tuple(test for test in tests if ("base-tests", test) not in batch)
    if cases:
        room_cases(root, *cases)
        batch.update({("base-tests", test): True for test in cases})
    return key



ROOT_REVIEWS = {
    'L-P28': Review(
        '365eb9f34d0f579932d19e79699a57f3004588024e9bc032893e4491ed4054a4',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
        },
        partial(replay_base, 'L-P28', ('closed',), ('tests/test_closed.py',)),
        requires=(),
    ),
    'X:thiele_machine_math_spec:spec:closed-world': Review(
        '087405ff6c1b2c2374a8ed691f3529c9fc82e834a0bddbda3819be1bb66b0888',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:closed-world', ('closed',), ('tests/test_closed.py',)),
        requires=('L-P28',),
    ),
    'L-P28b': Review(
        'dbbab1fc4d4d5337fa0eaff0bb542ccee1020ec232d7f895f3f411b1c06b4602',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'L-P28b', ('closed', 'forced'), ('tests/test_closed.py', 'tests/test_forced.py')),
        requires=('L-P28',),
    ),
    'X:thiele_machine_math_spec:spec:tickets': Review(
        'f4ac11ebf93313696e352466139de7b91fa34180869657af41d1e1b76122bdd8',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:tickets', ('closed', 'forced'), ('tests/test_closed.py', 'tests/test_forced.py')),
        requires=('L-P28b',),
    ),
    'X:thiele_machine_math_spec:spec:table-price': Review(
        'bb2633a4fb7f3dcdf91c00115782bee208440cec7e6f3961d67d84e6d21064b2',
        {**WRITTEN,
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:table-price', ('forced',), ('tests/test_forced.py',)),
        requires=(),
    ),
    'L-P28c': Review(
        '18f4076aaa6e7d0d828dea1f311751480da341b94bb0ab7aee1ddfc224f6acf3',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'L-P28c', ('closed', 'forced'), ('tests/test_closed.py', 'tests/test_forced.py')),
        requires=('L-P28', 'L-P28b'),
    ),
    'X:thiele_machine_math_spec:spec:definition-follows': Review(
        '6c01e9debd54874cb063772bf773eef958caa5eaedd01c3409c0819210f359e5',
        {**WRITTEN,
         'research/frame/Closed.v': 'e398c859de2c35a1d57b5a794269168254417cdf1efca615475651aa6bbb3a52',
         'research/frame/check_closed.py': '02244272a0cecdb1d53da859dabdefa3b7dcd070f458a41dc225922172e8493a',
         'tests/test_closed.py': 'a3bf0ffa7dd62157ac7d16707fa2ad563b3ab7be9fad21b3fa825b287f5f5d62',
         'research/frame/closed_world.md': 'bd7a0f60b47887fb248f356be0a7cb59b38ce57e57ad00cac957560ba545ab85',
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:definition-follows', ('closed', 'forced'), ('tests/test_closed.py', 'tests/test_forced.py')),
        requires=('L-P28c', 'X:thiele_machine_math_spec:spec:table-price'),
    ),
    'X:thiele_machine_math_spec:remark-after-spec:definition-follows': Review(
        'c501ab56d039d62c2a2d103ea58ba5d03b701bdae828fb63f90b0fde3329453c',
        {**WRITTEN,
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:remark-after-spec:definition-follows', ('forced',), ('tests/test_forced.py',)),
        requires=('X:thiele_machine_math_spec:spec:definition-follows',),
    ),
    'L-P28d': Review(
        '11befa109fc0bd74fa13ed7ede51f791a76e304e3215bd9a03d1385e877a70c4',
        {**WRITTEN,
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'L-P28d', ('forced',), ('tests/test_forced.py',)),
        requires=(),
    ),
    'X:thiele_machine_math_spec:spec:holds-a-point': Review(
        'ea09fea401d48ba06dda4b4314ec98804b697134f1eec6ad1c6202ba1f9550c0',
        {**WRITTEN,
         'research/frame/Forced.v': 'b0cd59f562f24cc638cf60e98f6e2671ccf80ba59c7fcfa363f0850aa0bea2ac',
         'research/frame/check_forced.py': 'f309034153aa5627a810cccb0164d4edb0bcd36956fcebf383402d6692e79045',
         'tests/test_forced.py': 'dc94d099cde828a40942b836b7b4ea29d27e73e4ae689339842078c0bbf34f5c',
         'research/frame/forced_price.md': 'ef94d78f8fd84e057ac0f20a9be8f12f621ba7d49d90d2623f292e2f90580d32',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:holds-a-point', ('forced',), ('tests/test_forced.py',)),
        requires=('L-P28d',),
    ),
    'L-P28e': Review(
        'd5e3b551f8ae62b1f7044ef910c872ce2b9b48912973293c30cf65b6f284ee38',
        {**WRITTEN,
         'research/frame/ClosedNoisy.v': '8a281e09cecc85752f002ddd3fd6ae103b798e9fefebd9e846000c3972e562b3',
         'research/frame/check_closed_noisy.py': '28049a6116901b7c400deb0c77ef1169db7da0c2cb82e61e24b1923d41201c64',
         'tests/test_closed_noisy.py': 'e1c098a9375ba392a385020912eaf82f7bd498fcc88059e04724457b1e74a040',
        },
        partial(replay_base, 'L-P28e', ('noisy',), ('tests/test_closed_noisy.py',)),
        requires=('L-P28',),
    ),
    'X:thiele_machine_math_spec:spec:closed-noisy': Review(
        'd581017782592cac68b76ef043ef58fc35c861cbc65a03087e96fbc7b07e66f8',
        {**WRITTEN,
         'research/frame/ClosedNoisy.v': '8a281e09cecc85752f002ddd3fd6ae103b798e9fefebd9e846000c3972e562b3',
         'research/frame/check_closed_noisy.py': '28049a6116901b7c400deb0c77ef1169db7da0c2cb82e61e24b1923d41201c64',
         'tests/test_closed_noisy.py': 'e1c098a9375ba392a385020912eaf82f7bd498fcc88059e04724457b1e74a040',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:closed-noisy', ('noisy',), ('tests/test_closed_noisy.py',)),
        requires=('L-P28e',),
    ),
    'ROOT': Review(
        '3092632d3f9ebd81f8f59eda8995c666252066f9a0432eb87d597652de4dd11b',
        {**WRITTEN,
         'research/frame/Root.v': '829398277ce363bdac2dcfd84133c82492d5e0d004ceffe1b9e384fe8809ef6b',
         'research/frame/RootPremises.v': 'b3da6e8ac87f6f25d14c8dc7c638b61ed5f6bf48f63a062f80ba78ac790890f9',
         'research/frame/ButtonLaw.v': '740f81024785ca90331d167de8f87fa8926d470949d297742b83884b17d8f997',
         'coq/kernel/foundation/AxCore.v': '206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382',
         'coq/kernel/foundation/AxMerge.v': '79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56',
         'coq/kernel/foundation/AxThiele.v': '53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab',
         'coq/kernel/nfi/CommitmentVsErasure.v': 'f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390',
         'coq/kernel/nfi/PermanentCertification.v': '0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277',
         'research/frame/check_root.py': '3f264905eace493f49d4a502759d38b6349467ad74441ec9ebf83883e059b2b9',
         'research/frame/check_root_premises.py': '4f62d7ba65325b15b4e34b2b3cfd58ef65610bf307bfe78dde13c723524f42c9',
         'tests/test_root.py': '29cdbb1899186861e82dc3a67d3636243a046c51e734d2aa02abe6bfdb4430c6',
         'tests/test_root_premises.py': '04798d7151d19022dc367cdfed2ac8eb5dc3628854678f9926e23c7c89270911',
        },
        partial(replay_base, 'ROOT', ('root', 'premises'), ('tests/test_root.py', 'tests/test_root_premises.py')),
        requires=(),
    ),
    'L-P28f': Review(
        '209206d301b3c89855e665edf963e12cefcab8a4cd8951877f5238e0918b75e9',
        {**WRITTEN,
         'research/frame/Root.v': '829398277ce363bdac2dcfd84133c82492d5e0d004ceffe1b9e384fe8809ef6b',
         'research/frame/RootPremises.v': 'b3da6e8ac87f6f25d14c8dc7c638b61ed5f6bf48f63a062f80ba78ac790890f9',
         'research/frame/ButtonLaw.v': '740f81024785ca90331d167de8f87fa8926d470949d297742b83884b17d8f997',
         'coq/kernel/foundation/AxCore.v': '206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382',
         'coq/kernel/foundation/AxMerge.v': '79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56',
         'coq/kernel/foundation/AxThiele.v': '53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab',
         'coq/kernel/nfi/CommitmentVsErasure.v': 'f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390',
         'coq/kernel/nfi/PermanentCertification.v': '0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277',
         'research/frame/check_root.py': '3f264905eace493f49d4a502759d38b6349467ad74441ec9ebf83883e059b2b9',
         'research/frame/check_root_premises.py': '4f62d7ba65325b15b4e34b2b3cfd58ef65610bf307bfe78dde13c723524f42c9',
         'tests/test_root.py': '29cdbb1899186861e82dc3a67d3636243a046c51e734d2aa02abe6bfdb4430c6',
         'tests/test_root_premises.py': '04798d7151d19022dc367cdfed2ac8eb5dc3628854678f9926e23c7c89270911',
        },
        partial(replay_base, 'L-P28f', ('root', 'premises'), ('tests/test_root.py', 'tests/test_root_premises.py')),
        requires=('ROOT',),
    ),
    'X:thiele_machine_math_spec:spec:root': Review(
        '353045c802bf7ad6e312703434733c977600945b2763b9eb15855e4e88ebaabc',
        {**WRITTEN,
         'research/frame/Root.v': '829398277ce363bdac2dcfd84133c82492d5e0d004ceffe1b9e384fe8809ef6b',
         'research/frame/RootPremises.v': 'b3da6e8ac87f6f25d14c8dc7c638b61ed5f6bf48f63a062f80ba78ac790890f9',
         'research/frame/ButtonLaw.v': '740f81024785ca90331d167de8f87fa8926d470949d297742b83884b17d8f997',
         'coq/kernel/foundation/AxCore.v': '206d8c50ac28f87f0fb37bd24f81dd197ff8db554052c204d48c96d4c6dfa382',
         'coq/kernel/foundation/AxMerge.v': '79a880bbef2206800465b0082a69109fcc57e69aa2eeff03a7a6d23c04266e56',
         'coq/kernel/foundation/AxThiele.v': '53b8d9c155b7eb0753cddff87413c74ee5936605868be09090acaaff24d33eab',
         'coq/kernel/nfi/CommitmentVsErasure.v': 'f6b77b168c45d04755eb586067cbea84d48ff7babc605e695e3b55a1d493c390',
         'coq/kernel/nfi/PermanentCertification.v': '0bc1a8ff2d6ca6773b7f5e487f75fee39c77b83f2467f0ffd987eaa7202ff277',
         'research/frame/check_root.py': '3f264905eace493f49d4a502759d38b6349467ad74441ec9ebf83883e059b2b9',
         'research/frame/check_root_premises.py': '4f62d7ba65325b15b4e34b2b3cfd58ef65610bf307bfe78dde13c723524f42c9',
         'tests/test_root.py': '29cdbb1899186861e82dc3a67d3636243a046c51e734d2aa02abe6bfdb4430c6',
         'tests/test_root_premises.py': '04798d7151d19022dc367cdfed2ac8eb5dc3628854678f9926e23c7c89270911',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:root', ('root', 'premises'), ('tests/test_root.py', 'tests/test_root_premises.py')),
        requires=('ROOT',),
    ),
    'ROOT-LEAN': Review(
        'ef896731021a2082bc4c34d34e36ceb3bbb484bf4072a7c782037d8ba805ce64',
        {**WRITTEN,
         'research/frame/Machine.lean': '51d287175bb8ae00974d57304c6b01e38bcb3766e2a017b45a528e80aa7f0e69',
         'research/frame/TwoBudgets.lean': '47b6553e0634a1dfcd3d009623ff3e6f3d16d367399628738a65e281dfd4ef02',
         'research/frame/check_machine.py': '838222a1fd1f74bd6cf0d2629065720131ab4dd7c61f7076aede2d35d6bd7ab5',
         'research/frame/lean_output.py': '68362e76d42d9c56ecff3c46d2b073f73d07b1d8ac0b4e5b08b0590ae158b61d',
         'tests/test_machine.py': 'f60ed829bfc58b347686423c015f56c30ff60f323b56db7ab182043c5526f157',
         'tests/test_lean_output.py': '4470e85607387aad2ad5b4b41bb67bc310a9e16ec526c7e4914fff10c3a297fc',
        },
        partial(replay_base, 'ROOT-LEAN', ('machine',), ('tests/test_machine.py', 'tests/test_lean_output.py')),
        requires=('ROOT',),
    ),
    'X:thiele_machine_math_spec:the-lean-form': Review(
        '9c996342dce0e923d6c6ca7ce14c99e0243a64b136869eb0496d15f10a01c7a1',
        {**WRITTEN,
         'research/frame/Machine.lean': '51d287175bb8ae00974d57304c6b01e38bcb3766e2a017b45a528e80aa7f0e69',
         'research/frame/TwoBudgets.lean': '47b6553e0634a1dfcd3d009623ff3e6f3d16d367399628738a65e281dfd4ef02',
         'research/frame/check_machine.py': '838222a1fd1f74bd6cf0d2629065720131ab4dd7c61f7076aede2d35d6bd7ab5',
         'research/frame/lean_output.py': '68362e76d42d9c56ecff3c46d2b073f73d07b1d8ac0b4e5b08b0590ae158b61d',
         'tests/test_machine.py': 'f60ed829bfc58b347686423c015f56c30ff60f323b56db7ab182043c5526f157',
         'tests/test_lean_output.py': '4470e85607387aad2ad5b4b41bb67bc310a9e16ec526c7e4914fff10c3a297fc',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:the-lean-form', ('machine',), ('tests/test_machine.py', 'tests/test_lean_output.py')),
        requires=('ROOT-LEAN',),
    ),
    'ROOT-STRIP': Review(
        '899f37cdb4f9c4d1c1945a373d65d3f3365e8c0c1e5bfefeb5c00a9fbb630632',
        {**WRITTEN,
         'research/frame/RootStrip.v': 'c197aee3c63e0ad3f177540c13acf1bcd90aa6f44fd7330478ef832643c70fe7',
         'monograph/checks/ch22_toll.v': '1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f',
         'coq/kernel/nfi/UniversalCertificationCost.v': '77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf',
         'research/uncomputation/decomposition/ch22_settle.v': '9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f',
         'research/frame/check_root_strip.py': '41843452bfbab1157248408c8a1901e2e4a9defa14b955e3fca21001cd50ba1b',
         'tests/test_root_strip.py': '4afcf936c4249c54e6708a66ae42c58039a884c2ceb9ef523051a47a469e138f',
        },
        partial(replay_base, 'ROOT-STRIP', ('strip',), ('tests/test_root_strip.py',)),
        requires=('ROOT',),
    ),
    'L-T36': Review(
        'd369aaf011321f7661251aff4568a61b09886438eb27d80f00a1e293a7c57caf',
        {**WRITTEN,
         'research/frame/RootStrip.v': 'c197aee3c63e0ad3f177540c13acf1bcd90aa6f44fd7330478ef832643c70fe7',
         'monograph/checks/ch22_toll.v': '1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f',
         'coq/kernel/nfi/UniversalCertificationCost.v': '77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf',
         'research/uncomputation/decomposition/ch22_settle.v': '9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f',
         'research/frame/check_root_strip.py': '41843452bfbab1157248408c8a1901e2e4a9defa14b955e3fca21001cd50ba1b',
         'tests/test_root_strip.py': '4afcf936c4249c54e6708a66ae42c58039a884c2ceb9ef523051a47a469e138f',
        },
        partial(replay_base, 'L-T36', ('strip',), ('tests/test_root_strip.py',)),
        requires=('ROOT-STRIP',),
    ),
    'ROOT-TREE': Review(
        'ff85ef91d9391c5ba94a23748685884fa9593387cf21dd235164dd6cd4bbd42b',
        {**WRITTEN,
         'research/frame/RootGraph.v': 'aa771761f1b29cb6f6102d28812782fdb22cf14bd7a78aad61dba6544aa7fe2b',
         'research/frame/RootTree.v': 'a356e60215d8ff4efd1f13fde18148da991b4a6783043a868c40eb9fcea2bb78',
         'research/frame/RootTreeAll.v': '2f2e0cfd158df30b29cef0f9039b02fdf541695de3702fb8ee74965d690f1ec7',
         'research/frame/RootTreeRoom.v': '500da270bae0b4768164fefa954895ac8bb38a433822371ca6eeb5a88b7b0d4c',
         'research/frame/VisitRoom.v': 'ba54f452cf5c194ff32aa953f67ced8bcfea0fe33282e717783825f1f9df01c0',
         'research/uncomputation/decomposition/TreePrices.v': '3d879dceba738447b60dcc2b26d12951ad567d0d08b6aaea4fb10d172d3c4fc7',
         'research/uncomputation/decomposition/TreeHome.v': '6146845f70e410f83f816fd5ce62c869f674c790ed5309b7e029748dd48cf3b9',
         'research/uncomputation/decomposition/stem/StemBoard.v': '4656b1bf69d8ba81862c1070d156523e7344b6521c3e522f1d17359ef2d37539',
         'research/uncomputation/decomposition/stem/Checks.v': '02b17bb23099ac54eead209fab1bce1af6591d943fae553b6db2c8a4da332255',
         'research/uncomputation/decomposition/stem/Projection.v': 'fce99a7fcb7721cc3e354b997e7deeac70fb3e0f6d3559cb67551ff0a919a88a',
         'research/uncomputation/decomposition/stem/StemProof.v': 'bac013582b84fc88a60aba591a19caf5bcee1b64b452873505fd7366165514ac',
         'research/uncomputation/decomposition/stem/Cut.v': '7089343056ff841db322b6508052d3234d0dabcb07104206099a7834804cceb7',
         'research/uncomputation/decomposition/stem/Track.v': '7e02a9a6fa0432a1522e6c4df2ccbf2cfe13378626c8cb95f131134c6c1d2ea8',
         'research/uncomputation/decomposition/stem/Bridge.v': '73eb97c20670e6b41c602fb4d438ac7074d0cbc453e9d53cf386456d0486df98',
         'research/uncomputation/decomposition/stem/Layout.v': 'ab1577396038ae00a1bdaddc072bd9e4fc2be5a5bffaf3d696813bc21a4a525a',
         'research/uncomputation/decomposition/stem/FirstJump.v': '3241bd24a9d96b9d5ade9b5a04dcb256f1f6097be9eecac444e1321032abb39e',
         'research/uncomputation/decomposition/stem/Residue.v': 'd06a38b9bf9001a48ffe68825646c6f3ba9dd1e2606dea95ca3820194c94438c',
         'research/uncomputation/decomposition/stem/Retained.v': '1400e547eb408ad69fc828f2ce2987037f9c6a0d48c3c9fc793ef7c568372cd0',
         'research/uncomputation/decomposition/stem/Mixed.v': '714d86e6cd771e1048dddbba79a67ae09c84b2db2cabf1ee1c06446500f0ae2f',
         'research/uncomputation/decomposition/stem/Anchor.v': 'd4c1bed7bb71e8c082e106604b643fa0896805bcc483582b127dfeda1dbfc28e',
         'research/uncomputation/decomposition/stem/Release.v': 'a101ec7ea9c36a7c5c2cdbafd934a68ba1d9460f796a4396eb34cd5291644d43',
         'research/uncomputation/decomposition/stem/Signals.v': 'ab75eee567a0a26be1bb96c15f7ffb72e0023352450b7bee605e9258e2eda0ee',
         'research/uncomputation/decomposition/stem/Five.v': 'd6ac360f73683d061aec4d829d19f3ad3d65a0d4d1b6ab08d9b29a2c0440439b',
         'research/uncomputation/decomposition/stem/Second.v': '58635a4b73f4b37841f51dfdd0e7a28b749824068e8ee9d390e157d579abe894',
         'research/uncomputation/decomposition/stem/LongLayout.v': '1b15eddbce7342e3206e4db239c7afc612f6b83268c3a80673730f1efb363037',
         'research/uncomputation/decomposition/stem/LongBoard.v': '54c8335ac8e26d9931f95a9be0021205209199ddbbc483c5a63a42dba2a3eadf',
         'research/uncomputation/decomposition/stem/Shared.v': '6f5afa6f2eeeacdcbf0c1c42e5531ae1749ff8dc6bcfa10684bb058b48a9d8f8',
         'research/uncomputation/decomposition/stem/Double.v': '49b148ab01b7b8feb4485b568f52047b257224344eb64f2b4ac278267a843a32',
         'research/uncomputation/decomposition/stem/StepProof.v': '1f3e827448abebe6885f55609835354ff24ebb47226f492d814bb1ebd4d066cc',
         'research/uncomputation/decomposition/stem/Jump.v': '8f6702272470cc7143038cb9d5e62d5724fa63d572f44da3868bcc679291834c',
         'research/uncomputation/decomposition/stem/diagram.py': '7c07c5344e9739379df983ed92195695da2396f897f07cf710dd62a1d0446636',
         'research/frame/check_root_graph.py': '97470c492d24775f9a376c87f0ad0fd165c7cd1d993155c72cd58297fa324380',
         'research/frame/check_root_tree_room.py': '18fde77a06b64e146c499689d47f1f9539f1d9b37066b830eacd8953104d8def',
         'tests/test_root_graph.py': '5803ac40b5ba8bd40bd993dbf45f1886df84fef918029528bc626bcaac6b8a5b',
         'tests/test_root_tree_room.py': '7e5c8480aef928549496aa1293f4ffa07e4cc36be55bb68010989a301edafd11',
        },
        partial(replay_base, 'ROOT-TREE', ('graph_all', 'tree_room'), ('tests/test_root_graph.py', 'tests/test_root_tree_room.py')),
        requires=('ROOT-STRIP',),
    ),
    'L-T36b': Review(
        'e8730aaf19fc65280656acc7506480b316e2780994223ce6daa0bc25605f8a39',
        {**WRITTEN,
         'research/frame/RootGraph.v': 'aa771761f1b29cb6f6102d28812782fdb22cf14bd7a78aad61dba6544aa7fe2b',
         'research/frame/RootTree.v': 'a356e60215d8ff4efd1f13fde18148da991b4a6783043a868c40eb9fcea2bb78',
         'research/frame/RootTreeAll.v': '2f2e0cfd158df30b29cef0f9039b02fdf541695de3702fb8ee74965d690f1ec7',
         'research/frame/RootTreeRoom.v': '500da270bae0b4768164fefa954895ac8bb38a433822371ca6eeb5a88b7b0d4c',
         'research/frame/VisitRoom.v': 'ba54f452cf5c194ff32aa953f67ced8bcfea0fe33282e717783825f1f9df01c0',
         'research/uncomputation/decomposition/TreePrices.v': '3d879dceba738447b60dcc2b26d12951ad567d0d08b6aaea4fb10d172d3c4fc7',
         'research/uncomputation/decomposition/TreeHome.v': '6146845f70e410f83f816fd5ce62c869f674c790ed5309b7e029748dd48cf3b9',
         'research/uncomputation/decomposition/stem/StemBoard.v': '4656b1bf69d8ba81862c1070d156523e7344b6521c3e522f1d17359ef2d37539',
         'research/uncomputation/decomposition/stem/Checks.v': '02b17bb23099ac54eead209fab1bce1af6591d943fae553b6db2c8a4da332255',
         'research/uncomputation/decomposition/stem/Projection.v': 'fce99a7fcb7721cc3e354b997e7deeac70fb3e0f6d3559cb67551ff0a919a88a',
         'research/uncomputation/decomposition/stem/StemProof.v': 'bac013582b84fc88a60aba591a19caf5bcee1b64b452873505fd7366165514ac',
         'research/uncomputation/decomposition/stem/Cut.v': '7089343056ff841db322b6508052d3234d0dabcb07104206099a7834804cceb7',
         'research/uncomputation/decomposition/stem/Track.v': '7e02a9a6fa0432a1522e6c4df2ccbf2cfe13378626c8cb95f131134c6c1d2ea8',
         'research/uncomputation/decomposition/stem/Bridge.v': '73eb97c20670e6b41c602fb4d438ac7074d0cbc453e9d53cf386456d0486df98',
         'research/uncomputation/decomposition/stem/Layout.v': 'ab1577396038ae00a1bdaddc072bd9e4fc2be5a5bffaf3d696813bc21a4a525a',
         'research/uncomputation/decomposition/stem/FirstJump.v': '3241bd24a9d96b9d5ade9b5a04dcb256f1f6097be9eecac444e1321032abb39e',
         'research/uncomputation/decomposition/stem/Residue.v': 'd06a38b9bf9001a48ffe68825646c6f3ba9dd1e2606dea95ca3820194c94438c',
         'research/uncomputation/decomposition/stem/Retained.v': '1400e547eb408ad69fc828f2ce2987037f9c6a0d48c3c9fc793ef7c568372cd0',
         'research/uncomputation/decomposition/stem/Mixed.v': '714d86e6cd771e1048dddbba79a67ae09c84b2db2cabf1ee1c06446500f0ae2f',
         'research/uncomputation/decomposition/stem/Anchor.v': 'd4c1bed7bb71e8c082e106604b643fa0896805bcc483582b127dfeda1dbfc28e',
         'research/uncomputation/decomposition/stem/Release.v': 'a101ec7ea9c36a7c5c2cdbafd934a68ba1d9460f796a4396eb34cd5291644d43',
         'research/uncomputation/decomposition/stem/Signals.v': 'ab75eee567a0a26be1bb96c15f7ffb72e0023352450b7bee605e9258e2eda0ee',
         'research/uncomputation/decomposition/stem/Five.v': 'd6ac360f73683d061aec4d829d19f3ad3d65a0d4d1b6ab08d9b29a2c0440439b',
         'research/uncomputation/decomposition/stem/Second.v': '58635a4b73f4b37841f51dfdd0e7a28b749824068e8ee9d390e157d579abe894',
         'research/uncomputation/decomposition/stem/LongLayout.v': '1b15eddbce7342e3206e4db239c7afc612f6b83268c3a80673730f1efb363037',
         'research/uncomputation/decomposition/stem/LongBoard.v': '54c8335ac8e26d9931f95a9be0021205209199ddbbc483c5a63a42dba2a3eadf',
         'research/uncomputation/decomposition/stem/Shared.v': '6f5afa6f2eeeacdcbf0c1c42e5531ae1749ff8dc6bcfa10684bb058b48a9d8f8',
         'research/uncomputation/decomposition/stem/Double.v': '49b148ab01b7b8feb4485b568f52047b257224344eb64f2b4ac278267a843a32',
         'research/uncomputation/decomposition/stem/StepProof.v': '1f3e827448abebe6885f55609835354ff24ebb47226f492d814bb1ebd4d066cc',
         'research/uncomputation/decomposition/stem/Jump.v': '8f6702272470cc7143038cb9d5e62d5724fa63d572f44da3868bcc679291834c',
         'research/uncomputation/decomposition/stem/diagram.py': '7c07c5344e9739379df983ed92195695da2396f897f07cf710dd62a1d0446636',
         'research/frame/check_root_graph.py': '97470c492d24775f9a376c87f0ad0fd165c7cd1d993155c72cd58297fa324380',
         'research/frame/check_root_tree_room.py': '18fde77a06b64e146c499689d47f1f9539f1d9b37066b830eacd8953104d8def',
         'tests/test_root_graph.py': '5803ac40b5ba8bd40bd993dbf45f1886df84fef918029528bc626bcaac6b8a5b',
         'tests/test_root_tree_room.py': '7e5c8480aef928549496aa1293f4ffa07e4cc36be55bb68010989a301edafd11',
        },
        partial(replay_base, 'L-T36b', ('graph_all', 'tree_room'), ('tests/test_root_graph.py', 'tests/test_root_tree_room.py')),
        requires=('ROOT-TREE',),
    ),
    'ROOT-MIX': Review(
        '2abc95bfd8c1f1df3b6c8130a0bb3d1bba50b46e2e14fa05a7d04a4cbdd9b21e',
        {**WRITTEN,
         'research/frame/RootMix.v': '5a0d51ae59b891a47b75639eabc504ccc79b8e187aca1cb4234a7191e796b616',
         'monograph/checks/ch22_mixexact.v': '744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151',
         'research/frame/check_root_mix.py': '87fa31dc13ee32f336e1c47cd8e0d45f2681c52b2137b6073e2389b4c13ccafc',
         'tests/test_root_mix.py': 'bb06cc952698bac11dd197be7e507d26d726b72a8e333fab2c7c1fc2cecdb168',
        },
        partial(replay_base, 'ROOT-MIX', ('mix',), ('tests/test_root_mix.py',)),
        requires=('ROOT-STRIP',),
    ),
    'L-T36c': Review(
        '79fbea58550eede90c3f68d974c2b831e86d661b292be575c0a04cf6c6772665',
        {**WRITTEN,
         'research/frame/RootMix.v': '5a0d51ae59b891a47b75639eabc504ccc79b8e187aca1cb4234a7191e796b616',
         'monograph/checks/ch22_mixexact.v': '744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151',
         'research/frame/check_root_mix.py': '87fa31dc13ee32f336e1c47cd8e0d45f2681c52b2137b6073e2389b4c13ccafc',
         'tests/test_root_mix.py': 'bb06cc952698bac11dd197be7e507d26d726b72a8e333fab2c7c1fc2cecdb168',
        },
        partial(replay_base, 'L-T36c', ('mix',), ('tests/test_root_mix.py',)),
        requires=('ROOT-MIX',),
    ),
    'X:thiele_machine_math_spec:spec:games-as-machines': Review(
        'ff7947805c89abfbeac3937ed8d5f724e865c205e9528396439a3f0a5cb8131e',
        {**WRITTEN,
         'research/frame/RootStrip.v': 'c197aee3c63e0ad3f177540c13acf1bcd90aa6f44fd7330478ef832643c70fe7',
         'monograph/checks/ch22_toll.v': '1cc6f52480bac27bd7d6f16cf398731f2333a18b2dc06b3027ea23a3ebc94e2f',
         'coq/kernel/nfi/UniversalCertificationCost.v': '77e044962562770fe1c5dbc417aacd21d810962c05c468d859d7148a014889cf',
         'research/uncomputation/decomposition/ch22_settle.v': '9a107199978e3622d99d2c0eac0e2d2244e7ca6569246befe75f6e74952c114f',
         'research/frame/check_root_strip.py': '41843452bfbab1157248408c8a1901e2e4a9defa14b955e3fca21001cd50ba1b',
         'tests/test_root_strip.py': '4afcf936c4249c54e6708a66ae42c58039a884c2ceb9ef523051a47a469e138f',
         'research/frame/RootGraph.v': 'aa771761f1b29cb6f6102d28812782fdb22cf14bd7a78aad61dba6544aa7fe2b',
         'research/frame/RootTree.v': 'a356e60215d8ff4efd1f13fde18148da991b4a6783043a868c40eb9fcea2bb78',
         'research/frame/RootTreeAll.v': '2f2e0cfd158df30b29cef0f9039b02fdf541695de3702fb8ee74965d690f1ec7',
         'research/frame/RootTreeRoom.v': '500da270bae0b4768164fefa954895ac8bb38a433822371ca6eeb5a88b7b0d4c',
         'research/frame/VisitRoom.v': 'ba54f452cf5c194ff32aa953f67ced8bcfea0fe33282e717783825f1f9df01c0',
         'research/uncomputation/decomposition/TreePrices.v': '3d879dceba738447b60dcc2b26d12951ad567d0d08b6aaea4fb10d172d3c4fc7',
         'research/uncomputation/decomposition/TreeHome.v': '6146845f70e410f83f816fd5ce62c869f674c790ed5309b7e029748dd48cf3b9',
         'research/uncomputation/decomposition/stem/StemBoard.v': '4656b1bf69d8ba81862c1070d156523e7344b6521c3e522f1d17359ef2d37539',
         'research/uncomputation/decomposition/stem/Checks.v': '02b17bb23099ac54eead209fab1bce1af6591d943fae553b6db2c8a4da332255',
         'research/uncomputation/decomposition/stem/Projection.v': 'fce99a7fcb7721cc3e354b997e7deeac70fb3e0f6d3559cb67551ff0a919a88a',
         'research/uncomputation/decomposition/stem/StemProof.v': 'bac013582b84fc88a60aba591a19caf5bcee1b64b452873505fd7366165514ac',
         'research/uncomputation/decomposition/stem/Cut.v': '7089343056ff841db322b6508052d3234d0dabcb07104206099a7834804cceb7',
         'research/uncomputation/decomposition/stem/Track.v': '7e02a9a6fa0432a1522e6c4df2ccbf2cfe13378626c8cb95f131134c6c1d2ea8',
         'research/uncomputation/decomposition/stem/Bridge.v': '73eb97c20670e6b41c602fb4d438ac7074d0cbc453e9d53cf386456d0486df98',
         'research/uncomputation/decomposition/stem/Layout.v': 'ab1577396038ae00a1bdaddc072bd9e4fc2be5a5bffaf3d696813bc21a4a525a',
         'research/uncomputation/decomposition/stem/FirstJump.v': '3241bd24a9d96b9d5ade9b5a04dcb256f1f6097be9eecac444e1321032abb39e',
         'research/uncomputation/decomposition/stem/Residue.v': 'd06a38b9bf9001a48ffe68825646c6f3ba9dd1e2606dea95ca3820194c94438c',
         'research/uncomputation/decomposition/stem/Retained.v': '1400e547eb408ad69fc828f2ce2987037f9c6a0d48c3c9fc793ef7c568372cd0',
         'research/uncomputation/decomposition/stem/Mixed.v': '714d86e6cd771e1048dddbba79a67ae09c84b2db2cabf1ee1c06446500f0ae2f',
         'research/uncomputation/decomposition/stem/Anchor.v': 'd4c1bed7bb71e8c082e106604b643fa0896805bcc483582b127dfeda1dbfc28e',
         'research/uncomputation/decomposition/stem/Release.v': 'a101ec7ea9c36a7c5c2cdbafd934a68ba1d9460f796a4396eb34cd5291644d43',
         'research/uncomputation/decomposition/stem/Signals.v': 'ab75eee567a0a26be1bb96c15f7ffb72e0023352450b7bee605e9258e2eda0ee',
         'research/uncomputation/decomposition/stem/Five.v': 'd6ac360f73683d061aec4d829d19f3ad3d65a0d4d1b6ab08d9b29a2c0440439b',
         'research/uncomputation/decomposition/stem/Second.v': '58635a4b73f4b37841f51dfdd0e7a28b749824068e8ee9d390e157d579abe894',
         'research/uncomputation/decomposition/stem/LongLayout.v': '1b15eddbce7342e3206e4db239c7afc612f6b83268c3a80673730f1efb363037',
         'research/uncomputation/decomposition/stem/LongBoard.v': '54c8335ac8e26d9931f95a9be0021205209199ddbbc483c5a63a42dba2a3eadf',
         'research/uncomputation/decomposition/stem/Shared.v': '6f5afa6f2eeeacdcbf0c1c42e5531ae1749ff8dc6bcfa10684bb058b48a9d8f8',
         'research/uncomputation/decomposition/stem/Double.v': '49b148ab01b7b8feb4485b568f52047b257224344eb64f2b4ac278267a843a32',
         'research/uncomputation/decomposition/stem/StepProof.v': '1f3e827448abebe6885f55609835354ff24ebb47226f492d814bb1ebd4d066cc',
         'research/uncomputation/decomposition/stem/Jump.v': '8f6702272470cc7143038cb9d5e62d5724fa63d572f44da3868bcc679291834c',
         'research/uncomputation/decomposition/stem/diagram.py': '7c07c5344e9739379df983ed92195695da2396f897f07cf710dd62a1d0446636',
         'research/frame/check_root_graph.py': '97470c492d24775f9a376c87f0ad0fd165c7cd1d993155c72cd58297fa324380',
         'research/frame/check_root_tree_room.py': '18fde77a06b64e146c499689d47f1f9539f1d9b37066b830eacd8953104d8def',
         'tests/test_root_graph.py': '5803ac40b5ba8bd40bd993dbf45f1886df84fef918029528bc626bcaac6b8a5b',
         'tests/test_root_tree_room.py': '7e5c8480aef928549496aa1293f4ffa07e4cc36be55bb68010989a301edafd11',
         'research/frame/RootMix.v': '5a0d51ae59b891a47b75639eabc504ccc79b8e187aca1cb4234a7191e796b616',
         'monograph/checks/ch22_mixexact.v': '744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151',
         'research/frame/check_root_mix.py': '87fa31dc13ee32f336e1c47cd8e0d45f2681c52b2137b6073e2389b4c13ccafc',
         'tests/test_root_mix.py': 'bb06cc952698bac11dd197be7e507d26d726b72a8e333fab2c7c1fc2cecdb168',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:games-as-machines', ('strip', 'graph_all', 'tree_room', 'mix'), ('tests/test_root_strip.py', 'tests/test_root_graph.py', 'tests/test_root_tree_room.py', 'tests/test_root_mix.py')),
        requires=('L-T36', 'L-T36b', 'L-T36c'),
    ),
    'L-T36d': Review(
        '00bb28c876a70dc80ae128c4fabf06ffbd529ce5ce0480ebf15c4f21b9a02602',
        {**WRITTEN,
         'research/frame/StripPrice.v': 'cab3897766a3fed2a0a1e91a6b5fe7d5a49cfbc275a5631341b0cd200e6de52b',
         'research/frame/GraphPrice.v': '95b22efc62140f9f71860aa3fbbdf360d460686c6c39e6aa666cac6d562cc312',
         'research/frame/MixPrice.v': '8fe12db6ba7631229fd8945d34f8882fc936e7ed39f88b3e852f85909752f243',
         'research/frame/check_strip_price.py': '567deb7dee18c6f74866639919d54fd09c0941c356115b75e66bf2779df959f1',
         'research/frame/check_graph_price.py': '07a46c16d33cb6a85108aad512df87a3e3760f27a5aaee61a307ea295ad07e61',
         'research/frame/check_mix_price.py': 'bdbf38a162b6fe74ee3896ef6d82bac141d79ebc72184843918df552f7c8c930',
         'tests/test_strip_price.py': '08ff803a9e97c7bd7b4b062107b7a41bc2d275a6012e853e8099cb5afdcc9bbb',
         'tests/test_graph_price.py': '2b90bc2936721af833d65c83acc56dea1840dd309ab6e3b9aac21589c7ca0054',
         'tests/test_mix_price.py': '4c0c506eab35771a9fde2f7b21ed8b2b4c2bb96616f3be403763bbda446bab06',
        },
        partial(replay_base, 'L-T36d', ('strip_price', 'graph_price', 'mix_price'), ('tests/test_strip_price.py', 'tests/test_graph_price.py', 'tests/test_mix_price.py')),
        requires=('ROOT-STRIP', 'ROOT-TREE', 'ROOT-MIX'),
    ),
    'X:thiele_machine_math_spec:spec:card-is-table': Review(
        'fdedef12edee67a5643d0b6b081f7f739cc5ac22f52c0f8588aa8691f42be6ec',
        {**WRITTEN,
         'research/frame/StripPrice.v': 'cab3897766a3fed2a0a1e91a6b5fe7d5a49cfbc275a5631341b0cd200e6de52b',
         'research/frame/GraphPrice.v': '95b22efc62140f9f71860aa3fbbdf360d460686c6c39e6aa666cac6d562cc312',
         'research/frame/MixPrice.v': '8fe12db6ba7631229fd8945d34f8882fc936e7ed39f88b3e852f85909752f243',
         'research/frame/check_strip_price.py': '567deb7dee18c6f74866639919d54fd09c0941c356115b75e66bf2779df959f1',
         'research/frame/check_graph_price.py': '07a46c16d33cb6a85108aad512df87a3e3760f27a5aaee61a307ea295ad07e61',
         'research/frame/check_mix_price.py': 'bdbf38a162b6fe74ee3896ef6d82bac141d79ebc72184843918df552f7c8c930',
         'tests/test_strip_price.py': '08ff803a9e97c7bd7b4b062107b7a41bc2d275a6012e853e8099cb5afdcc9bbb',
         'tests/test_graph_price.py': '2b90bc2936721af833d65c83acc56dea1840dd309ab6e3b9aac21589c7ca0054',
         'tests/test_mix_price.py': '4c0c506eab35771a9fde2f7b21ed8b2b4c2bb96616f3be403763bbda446bab06',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:card-is-table', ('strip_price', 'graph_price', 'mix_price'), ('tests/test_strip_price.py', 'tests/test_graph_price.py', 'tests/test_mix_price.py')),
        requires=('L-T36d',),
    ),
    'ROOT-PARTS': Review(
        'a0bed9a0ab0e84ae45d3a3bbfcf377ea47dccfcd26eaeff9c56cf96a2db48324',
        {**WRITTEN,
         'research/uncomputation/algebraic/Kept.lean': '2cc80cc0c8414a0f1a0ad93f8266c14c49bbb385c2a238d13ad439a5fff8a27a',
         'research/uncomputation/algebraic/check_kept.py': 'b9654cbba7dfb13858ddbd14bba68b37d77eabdf1f078cbeeff5fa57c465564f',
         'research/frame/lean_output.py': '68362e76d42d9c56ecff3c46d2b073f73d07b1d8ac0b4e5b08b0590ae158b61d',
         'tests/test_kept.py': 'f92d4c1a44d14e91c7d084aa6428f381fecad4c92652a83022f7ade9bd8e596a',
         'research/frame/strip_law.py': '18eff9498eda74bbcadff8b0d9657d41651047670eeb2ba84c9ad62bf52ffee2',
         'tests/test_strip_law.py': '278504508d76572481d0a1f39345ad51820f4e988588ba445d22c5b90bfa608d',
         'research/frame/base_and_models.md': 'f67ad8941396beeb3c117d5d964ef7096eb1f55fd47c748f7f753a00b33ebf43',
         'research/frame/synthesis.md': '0e3cac5b3e793c0788c3f0cf8375eae908a8bfeada03a6d5775e1cd4b35ac82a',
         'research/frame/rooted.json': '033dad7c3f0c3b6b3bbf3bd339751cd7f6e6f8ab649e4272e73f059346ac47f3',
         'tests/test_rooted.py': '56e4d902940cec9c65e5e23a134daa94990f3f9f66548b275bb6c6153a7ee206',
         'research/frame/RootMix.v': '5a0d51ae59b891a47b75639eabc504ccc79b8e187aca1cb4234a7191e796b616',
         'monograph/checks/ch22_mixexact.v': '744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151',
         'research/frame/check_root_mix.py': '87fa31dc13ee32f336e1c47cd8e0d45f2681c52b2137b6073e2389b4c13ccafc',
         'tests/test_root_mix.py': 'bb06cc952698bac11dd197be7e507d26d726b72a8e333fab2c7c1fc2cecdb168',
        },
        partial(replay_base, 'ROOT-PARTS', ('kept', 'mix'), ('tests/test_kept.py', 'tests/test_strip_law.py', 'tests/test_rooted.py', 'tests/test_root_mix.py')),
        requires=('ROOT-STRIP', 'ROOT-TREE', 'ROOT-MIX'),
    ),
    'X:thiele_machine_math_spec:spec:base-and-models': Review(
        'c955f413a8d4ae1a65671a0216f9660220d863948d297e1af39206385bad16b0',
        {**WRITTEN,
         'research/uncomputation/algebraic/Kept.lean': '2cc80cc0c8414a0f1a0ad93f8266c14c49bbb385c2a238d13ad439a5fff8a27a',
         'research/uncomputation/algebraic/check_kept.py': 'b9654cbba7dfb13858ddbd14bba68b37d77eabdf1f078cbeeff5fa57c465564f',
         'research/frame/lean_output.py': '68362e76d42d9c56ecff3c46d2b073f73d07b1d8ac0b4e5b08b0590ae158b61d',
         'tests/test_kept.py': 'f92d4c1a44d14e91c7d084aa6428f381fecad4c92652a83022f7ade9bd8e596a',
         'research/frame/strip_law.py': '18eff9498eda74bbcadff8b0d9657d41651047670eeb2ba84c9ad62bf52ffee2',
         'tests/test_strip_law.py': '278504508d76572481d0a1f39345ad51820f4e988588ba445d22c5b90bfa608d',
         'research/frame/base_and_models.md': 'f67ad8941396beeb3c117d5d964ef7096eb1f55fd47c748f7f753a00b33ebf43',
         'research/frame/synthesis.md': '0e3cac5b3e793c0788c3f0cf8375eae908a8bfeada03a6d5775e1cd4b35ac82a',
         'research/frame/rooted.json': '033dad7c3f0c3b6b3bbf3bd339751cd7f6e6f8ab649e4272e73f059346ac47f3',
         'tests/test_rooted.py': '56e4d902940cec9c65e5e23a134daa94990f3f9f66548b275bb6c6153a7ee206',
         'research/frame/RootMix.v': '5a0d51ae59b891a47b75639eabc504ccc79b8e187aca1cb4234a7191e796b616',
         'monograph/checks/ch22_mixexact.v': '744f9a3e591809c552a918905b52fa6bb8336f34956e4a61d2ca52d6f0d2e151',
         'research/frame/check_root_mix.py': '87fa31dc13ee32f336e1c47cd8e0d45f2681c52b2137b6073e2389b4c13ccafc',
         'tests/test_root_mix.py': 'bb06cc952698bac11dd197be7e507d26d726b72a8e333fab2c7c1fc2cecdb168',
        },
        partial(replay_base, 'X:thiele_machine_math_spec:spec:base-and-models', ('kept', 'mix'), ('tests/test_kept.py', 'tests/test_strip_law.py', 'tests/test_rooted.py', 'tests/test_root_mix.py')),
        requires=('ROOT-PARTS',),
    ),
}
REVIEWS.update(ROOT_REVIEWS)
# The heat audit reads rows registered above, so it comes after them.
REVIEWS["HEAT"] = Review(
    "a54e58978f61502010869c1eec1aaef3b50637cb23045d4dc8430105fcbbb386",
    HEAT_EVIDENCE,
    replay_heat,
    requires=("L-73", "L-73b", "L-73c", "L-73d", "L-73e", "L-73f", "L-73g", "L-74", "L-75", "L-76",
              "L-84", "L-84b"),
)

POINTLAND_REVIEW = "research/papers/reviews/pointland_sources"
SPEC_POINT_REMARK = "X:thiele_machine_math_spec:remark-after-spec:pt-every"


def replay_point_remark(root: Path) -> str:
    # The passage record covers row P27 and the remark; --remark exits 0 only when every
    # clause of the remark rests on a text that was read and the whole record holds.
    subprocess.run([sys.executable, f"{POINTLAND_REVIEW}/verify.py", "--remark"], cwd=root, check=True)
    room_cases(root, "tests/test_pointland_sources_review.py")
    return SPEC_POINT_REMARK


# The remark credits the propositions above to their sources, so it follows them.
REVIEWS[SPEC_POINT_REMARK] = Review(
    "81eceda02382d0e81eef4e95f22a5964837b7df8b1d5f7d850f3d4cc7d4054ee",
    {
        **WRITTEN,
        f"{POINTLAND_REVIEW}/README.md": "faff7b79f5b5ebd9686d873ca5c76eb536dd141a27f6c91b0ed041ccf52a2a41",
        f"{POINTLAND_REVIEW}/passages.json": "c1f6c56b513aa12f8effc3ff7c0b5726021ca3ea6428c6534cc26f207044ef47",
        f"{POINTLAND_REVIEW}/verify.py": "a8207330f0f6bd0f359b138c3c28a4e254c8d4ca7637e331235ff2b7706ae17e",
        "tests/test_pointland_sources_review.py": "c884e880d5c9ec5e8079ccba123a32b27506467c9a5552a1cafb3c5376bdf129",
    },
    replay_point_remark,
    requires=("X:thiele_machine_math_spec:spec:pt-lost", "X:thiele_machine_math_spec:spec:pt-two-worlds",
              "X:thiele_machine_math_spec:spec:pt-any-kept", "X:thiele_machine_math_spec:spec:pt-every"),
)

# These obligations require distinct evidence in addition to the common reserve.
RESEARCH_DEPENDENCIES = {
    "MIX-RANGE": {"L-T30c",},
    "PAPERS": {
        "JOINT-TEST",
        "L-91b",
        "L-92b",
        "L-92c",
        "L-T14",
        "L-T18",
        "L-T22",
        "L-T25",
        "L-T25b",
        "L-T26",
        "L-T27",
        "L-T29",
        "L-T30",
        "L-T30b",
        "L-T30c",
        "L-T31",
        "L-T31b",
        "L-T33",
        "L-T34",
        "MEMORY",
        "PAPER-CLOCKS",
        "RETURN-44",
        "RETURN-69",
        "RETURN-BASE",
        "SCAN",
        "T26-FULL",
        "T35-ROOM",
        "TREE-ACROSS",
        "TREE-BRANCHES",
        "TREE-CARDS",
        "TREE-ELEVEN",
        "TREE-FILL",
        "TREE-MERGE",
        "TREE-NINE",
        "TREE-PHOTO",
        "TREE-PLAN",
        "TREE-RANKS",
        "TREE-REACH",
        "TREE-ROUTES",
        "TREE-SEVEN",
        "TREE-SPARE",
        "TREE-TEN",
        "TREE-TWELVE",
        "X:room_time_erasure:spec:cut",
        "X:room_time_erasure:spec:lone",
        "X:room_time_erasure:spec:prices",
        "X:room_time_erasure:spec:recipe",
        "X:room_time_erasure:spec:timelaw",
        "X:room_time_erasure:thm:floors",
        "X:room_time_erasure:thm:thresholds",
        "X:sealed_dephasing:last-layer",
        "X:sealed_dephasing:one",
        "X:sealed_dephasing:theorem",
        "X:thiele_machine_math_spec:spec:dephasing",
        "X:thiele_machine_math_spec:spec:dephasing-rate",
        "X:thiele_machine_math_spec:spec:last-layer",
        "X:thiele_machine_math_spec:spec:last-penny",
        "X:thiele_machine_math_spec:spec:last-penny-reading",
        "X:thiele_machine_math_spec:spec:mixing-clock",
        "X:thiele_machine_math_spec:spec:mixing-exact",
        "X:thiele_machine_math_spec:spec:mixing-wall",
        "X:thiele_machine_math_spec:spec:or-stream",
        "X:thiele_machine_math_spec:spec:or-stream-reading",
        "X:thiele_machine_math_spec:spec:reset-wire",
        "X:thiele_machine_math_spec:spec:tree-poly",
        "X:thiele_machine_math_spec:spec:wide-room",
    },
    "ECHO-FIVE": {"L-91q", "SYNTHESIS"},
    "MARK-ONE": {"MARK-SPLIT",},
    "PRICE": {"RELIANCE"},
    "RATE-LIMIT": {"L-91s", "L-91t"},
    "PAPER-CLOCKS": {"TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-TEN"},
    "JOINT-TEST": {"MEMORY", PAPER_SITE, PAPER_RESERVE},
    "L-56b": {"L-55", "L-56", "L-57"},
    "L-63c": {BOUNDED_LADDER},
    CREDITS: set(CREDIT_CHECKS),
    "L-60d": {"L-64", "L-65", "X:thiele_machine_math_spec:spec:fee-bond-budget"},
    "ALG-TREE": {"TREE-CALLS", "MARK-DATA"},
    PAPER_THRESHOLDS: {"TREE-PLAN"},
    "TREE-ACROSS": {"L-T21"},
    "X:thiele_machine_math_spec:spec:wide-room": {"TREE-PREFIX"},
    "X:thiele_machine_math_spec:spec:tree-poly": {"TREE-PREFIX"},
    "ALG-CHAIN": {"BINARY-CHAIN", "TWO-READS", "L-T14", "L-T18", "TOUR"},
    "MARK-CLOCK": {CENSUS},
    "MARK-DATA": {"MARK-CLOCK"},
    "MARK-BLOCK": {"MARK-CLOCK", "MARK-SPLIT", "MARK-WIDE", "MARK-ONE"},
    "MARK-WIDE": {"MARK-SPLIT"},
    "MARK-SPLIT": {"MARK-GROWTH"},
    "MARK-GROWTH": {"MARK-DATA"},
    "MARK-SPEED": {"MARK-GROWTH", "MARK-WIDE"},
    CENSUS: {"T26-FULL", "L-T26", "X:thiele_machine_math_spec:spec:last-penny"},
    "TREE-MEETING": {"TREE-PHOTO", "TREE-NINE", "TREE-TEN", "TREE-ELEVEN", "TREE-ACROSS"},
    "TREE-REACH": {"TREE-ACROSS"},
    "T35-ROOM": {"TREE-REACH", "TREE-MEETING", "TREE-SEVEN", "TREE-ACROSS", "TREE-MERGE", "TREE-FILL", "TREE-CARDS", "TREE-PLAN", "X:room_time_erasure:thm:thresholds"},
    "TREE-GENERAL": {"SET-A", "SET-B"},
    "BORROW": {"L-32"},
    "RULER": {"L-36", "X:thiele_machine_math_spec:spec:walking-arrow"},
    "WIRES": {"L-T29"},
    "CAMERA": {"L-63f", "L-117j"},
    "TREE-OFFERS": {"TREE-WEAVE", "TREE-CARDS"},
    "SYNTHESIS": {"FRAME", "MIRROR", "PHASE-GENERAL"},
    "MEMORY": {"L-92c", "APPOINTMENT"},
    "L-91b": {"MEMORY"},
    "L-91j": {"L-91d"},
    "WIDTH": {"REFILL", "SYNTHESIS"},
    "MASKS": {"WIDTH"},
    "CARD-PAIR": {"MASKS"},
    "DURATION": {"CARD-PAIR"},
    "L-91o": {"L-91n"},
    "RESERVOIR-LIMIT": {"L-91o"},
    "L-91q": {"L-91p"},
    "L-91r": {"L-91q"},
    "L-91s": {"L-91q"},
    "L-91t": {"L-91q"},
    "RESERVOIR-READ": {"L-91m", "L-91n", "L-91o", "L-91q", "L-91r", "L-91s", "L-91t", "ADVANCE"},
    "ADVANCE": {"SYNTHESIS"},
    "BREAKTHROUGH": {"SYNTHESIS", "ADVANCE"},
}


def evidence_stamp(root: Path, name: str):
    path = (root / name).resolve()
    if root not in path.parents or not path.is_file():
        raise ValueError(f"invalid evidence {name}")
    info = path.stat()
    if not info.st_size:
        raise ValueError(f"invalid evidence {name}")
    return path, info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def validate(root: Path, items: dict[str, Obligation], reviews: dict[str, Review]) -> None:
    if not items or inventory_digest(items) != INVENTORY_DIGEST:
        raise ValueError("Inventory changed. Inspect the register and ledger diff for lost or narrowed work")
    # The book and proof files recur across hundreds of claims. Share reads
    # only within this pass. After replay validate() starts from zero again.
    stamps, hashes = {}, {}
    validated = set()
    for key, review in reviews.items():
        if key in FIVE_CLOCK and not {"L-T30", *FIVE_CLOCK[:FIVE_CLOCK.index(key)]}.issubset(review.requires):
            raise ValueError(f"{key}: missing clock comparisons")
        if key == SPEC_MEMORY and not {"L-91b", PAPER_CLOCK}.issubset(review.requires):
            raise ValueError("missing matrix and clock checks")
        if key == SPEC_SERVICE and not {SPEC_MEMORY, "MEMORY", "APPOINTMENT"}.issubset(review.requires):
            raise ValueError("missing service schedule or enlarged memory")
        if key == "L-91p" and "RESERVOIR-LIMIT" not in review.requires:
            raise ValueError("L-91p: missing full depth proof replay")
        if key == "ODD-CLOCK" and not {"DURATION", "L-91i"}.issubset(review.requires):
            raise ValueError("ODD-CLOCK: missing short-run proof replay")
        if key in {"L-91k", "L-91l"} and "TWO-AGES" not in review.requires:
            raise ValueError(f"{key}: missing voting proof replay")
        if key == "L-71c" and not {"RELIANCE", "PRICE"}.issubset(review.requires):
            raise ValueError("L-71c: need both the chain and controlled message tests")
        if key in RESEARCH_DEPENDENCIES:
            if not RESEARCH_DEPENDENCIES[key].issubset(review.requires):
                raise ValueError(f"{key}: missing research dependency")
            separate = set(review.files) - {items[key].source, BOOK, WORKINGS, SPEC, MAP}
            for dependency in review.requires:
                if dependency in reviews:
                    separate.difference_update(reviews[dependency].files)
            if items[key].track == "Proof":
                separate = {name for name in separate if name.endswith((".v", ".lean"))}
            if not separate:
                raise ValueError(f"{key}: need distinct supporting evidence")
        if key in (TREE_SPACE, TREE_TIME):
            deps = {"L-T20", "L-T21"} if key == TREE_SPACE else {TREE_SPACE, "L-T25", "L-T25b"}
            if not deps.issubset(review.requires):
                raise ValueError(f"{key}: missing tree floor or clock")
            evidence = set(STOCK_EVIDENCE)
            if key == TREE_SPACE:
                evidence.remove("research/frame/TreeTimes.v")
            if not evidence.issubset(review.files):
                raise ValueError(f"{key}: missing stock comparison")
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
        # Correcting the printed claim at 133 must not drop the original
        # review. The h+3 theorem does not settle the 137-place case.
        # T35-DIST was withdrawn by the owner; the two first visits it
        # covered are printed as attained, with minimality by search only.
        if key in {"L-T35", "X:thiele_machine_math_spec:spec:tree-floors"}:
            if "T35-ROOM" not in review.requires:
                raise ValueError(f"{key}: need original split through 133")
        for name, expected in review.files.items():
            if name not in hashes:
                stamps[name] = evidence_stamp(root, name)
                hashes[name] = sha256(stamps[name][0].read_bytes()).hexdigest()
            if hashes[name] != expected:
                raise ValueError(f"{key}: evidence changed, review {name} again")
        validated.add(key)
    for name, stamp in stamps.items():
        if evidence_stamp(root, name) != stamp:
            raise ValueError(f"evidence changed during validation: {name}")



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


def review_counts(items, reviews, gone=()):
    """Separate repeat reviews of printed statements from research questions."""
    for track in ("Proof", "Evidence", "Delivery"):
        keys = [key for key, item in items.items() if item.track == track and key not in gone]
        remaining = [key for key in keys if key not in reviews]
        ledger = sum(k.startswith("L-") for k in remaining)
        text = sum(k.startswith("X:") for k in remaining)
        yield (f"{track} reviews registered {len(keys)-len(remaining)}/{len(keys)}. "
               f"Awaiting review by source — {ledger} ledger, {text} printed, "
               f"{len(remaining)-ledger-text} named tasks.")


# These large kernel checks each get a fresh runner. Every other current
# or future review defaults to the book job. Only progress CI can partition.
TREE_JOBS = {"tree-9": "TREE-NINE", "tree-10": "TREE-TEN",
             "tree-11": "TREE-ELEVEN", "tree-12": "TREE-TWELVE",
             "tree-thresholds": PAPER_THRESHOLDS, "tree-marks": "MARK-CLOCK",
             "tree-meeting": "TREE-MEETING"}
# Keep the entire shared Lean rebuild in one process. It reports all
# nine obligations together and cannot grant a closure verdict.
RESERVOIR_JOB = ("L-91o", "RESERVOIR-LIMIT", "L-91p", "L-91q", "L-91r",
                 "L-91s", "L-91t", "RATE-LIMIT", "ECHO-FIVE")
# The book replay needs about ten hours on a hosted runner, past the six
# hour job limit. It runs as four jobs of about two and a half hours each,
# split at these reviews in register order (measured from CI logs of
# 21 and 22 December 2026). A review checked by a shared batch script, or
# by the shared base checks, runs in the job of the first review that uses
# it, so a batch is never run twice.
BOOK_PARTS = ("book", "book-2", "book-3", "book-4")
BOOK_SPLITS = ("L-91b", "TREE-CARDS", "L-P28")
PARTITIONS = ("five", *BOOK_PARTS, "reservoir", *TREE_JOBS)


TREE_TWELVE_STAGES = "TREE_TWELVE_STAGES"


def shared_anchor(key):
    """The first review run by the same shared replay as key, or key."""
    replay = REVIEWS[key].replay

    def same(other):
        theirs = REVIEWS[other].replay
        if isinstance(replay, BatchReplay):
            return isinstance(theirs, BatchReplay) and theirs.script == replay.script
        return getattr(theirs, "func", None) is replay_base
    if isinstance(replay, BatchReplay) or getattr(replay, "func", None) is replay_base:
        return next(other for other in REVIEWS if same(other))
    return key


def book_part(key):
    if key not in REVIEWS:
        return BOOK_PARTS[0]
    order = list(REVIEWS)
    place = order.index(shared_anchor(key))
    return BOOK_PARTS[sum(place >= order.index(split) for split in BOOK_SPLITS)]


def replay_partition(key):
    if key in FIVE_CLOCK:
        return "five"
    if key in RESERVOIR_JOB:
        return "reservoir"
    job = next((job for job, item in TREE_JOBS.items() if item == key), None)
    return job or book_part(key)


def check(root: Path, reviews: dict[str, Review], mode: str, partition=None) -> int:
    if os.environ.get(TREE_TWELVE_STAGES) and partition != "tree-12":
        raise ValueError("staged tree files serve the tree-12 progress job alone")
    if partition is not None:
        if mode != "replay" or partition not in PARTITIONS:
            raise ValueError("only a full replay can certify closure")
        if not set(FIVE_CLOCK) <= reviews.keys():
            raise ValueError("incomplete clock registration")
        if not set(TREE_JOBS.values()) <= reviews.keys():
            raise ValueError("incomplete tree registration")
        if not set(RESERVOIR_JOB) <= reviews.keys():
            raise ValueError("incomplete reservoir registration")
        if not set(BOOK_SPLITS) <= REVIEWS.keys():
            raise ValueError("a book split point is not registered")
        print(f"Partial CI replay ({partition}). All partitions are required. No final sign-off.")
    items = inventory(root)
    validate(root, items, reviews)
    if mode == "markdown":
        print_register(items, reviews)
        return 0
    gone = withdrawn(root, items)
    if gone.keys() & reviews.keys():
        raise ValueError("A withdrawn task cannot also be registered as reviewed")
    print(*review_counts(items, reviews, gone), sep="\n")
    print("One result can occur in several places. These counts track reviews, not distinct theorems.")
    pending = [key for key in items if key not in reviews and key not in gone]
    for track in ("Proof", "Evidence", "Delivery"):
        keys = [key for key in pending if items[key].track == track]
        print(f"{track} still awaiting review ({len(keys)}):", " ".join(keys))
    print(f"Withdrawn by the owner ({len(gone)}):", " ".join(gone))
    print(f"{len(items)} obligations, {len(pending)} without reviews, {len(gone)} withdrawn. Registered for replay:",
          " ".join(reviews) or "none", flush=True)
    if mode == "status":
        print("Inventory only. No replays performed.")
        return 0
    if mode == "require" and pending:
        print("OPEN. Final sign-off refused before replay.", file=sys.stderr)
        return 1
    batch = {}
    for key, review in reviews.items():
        if partition and replay_partition(key) != partition:
            continue
        print(f"Replaying {key}", flush=True)
        replay = review.replay
        try:
            shared = isinstance(replay, BatchReplay) or getattr(replay, "func", None) is replay_base
            confirmed = replay(root, batch) if shared else replay(root)
            if confirmed != key:
                raise ValueError(f"{key}: verifier did not confirm this obligation")
        except Exception as error:
            # stdout also goes to the GitHub step summary. Preserve the exception
            # and exit status, including any captured proof-checker output.
            detail = " ".join(str(error).split())[:600]
            print(f"Evidence replay failed at {key} ({type(error).__name__}) {detail}", flush=True)
            raise
    # A long verification can overlap an edit. Never certify stale inputs.
    validate(root, inventory(root), reviews)
    if partition:
        print(f"Partial replay passed ({partition}). No closure verdict.")
    elif pending:
        print("OPEN. Remaining obligations block completion.")
    else:
        print("Local replays passed. Check full CI and review this exact revision.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("status", "replay", "require", "markdown"), default="require")
    parser.add_argument("--partition", choices=PARTITIONS,
                        help="Parallel CI replays only. No partition can grant sign-off.")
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
        return check(ROOT, REVIEWS, args.mode, args.partition)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        if isinstance(error, subprocess.CalledProcessError) and error.stdout:
            print(error.stdout, file=sys.stderr)
        print(f"Closure check failed: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
