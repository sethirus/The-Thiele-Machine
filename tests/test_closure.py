"""Regression cases for the difference between inventory, evidence and closure."""

from dataclasses import replace
from pathlib import Path
import os
import re
import subprocess

import pytest

from scripts import check_closure as gate
from research.uncomputation.decomposition.settle import chain_table


def test_inventory_covers_every_printed_row():
    items = gate.inventory(gate.ROOT)
    gate.validate(gate.ROOT, items, gate.REVIEWS)
    assert items["L-91d"].track == "Proof"
    ledger = {
        "L-" + line.split(r".\enspace ")[0].strip()
        for line in (gate.ROOT / gate.BOOK).read_text().splitlines()
        if r".\enspace " in line and line.endswith(r"\\") and " & " in line
    }
    assert {key for key in items if key.startswith("L-")} == ledger
    assert {gate.LEVER_STATEMENT, "X:sealed_dephasing:theorem", "X:room_time_erasure:spec:prices"} <= items.keys()
    assert {"L-T35", "L-91b", "L-117k", "RETURN-44", "RETURN-69", "TREE-WEAVE", "TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-ROUTES", "TREE-TEN", "TREE-SPARE", "TREE-MEETING", "TREE-SEVEN", "TREE-MERGE", "TREE-RANKS", "TREE-BRANCHES", "TREE-FILL", "TREE-ELEVEN", "TREE-TWELVE", "TREE-TWELVE", "TREE-PRUNE", "TREE-PLAN", "TREE-OFFERS", "MIRROR", "PHASE-CUT", "PHASE-CODE", "L-91d", "REFILL", "L-91e", "WIDTH", "MASKS", "CARD-PAIR", "MEMORY", "APPOINTMENT", "L-91f", "L-91g", "L-91h", "L-91i", "L-91j", "L-91k", "L-91l", "DURATION", "PHASE-ORBITS", "PHASE-GENERAL", "SYNTHESIS", "BREAKTHROUGH", "TWO-AGES", "RESERVOIR-LIMIT", "RESERVOIR-READ", "ADVANCE"} <= items.keys()


@pytest.mark.parametrize("key", ["L-T35", "TREE-CLEAN", "TREE-WEAVE", "TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-ROUTES", "TREE-TEN", "TREE-SPARE", "TREE-MEETING", "TREE-SEVEN", "TREE-MERGE", "TREE-RANKS", "TREE-BRANCHES", "TREE-FILL", "TREE-ELEVEN", "TREE-TWELVE", "TREE-TWELVE", "TREE-PRUNE", "TREE-PLAN", "TREE-OFFERS", "MIRROR", "PHASE-CUT", "PHASE-CODE", "L-91d", "REFILL", "L-91e", "WIDTH", "MASKS", "CARD-PAIR", "MEMORY", "APPOINTMENT", "L-91f", "L-91g", "L-91h", "L-91i", "L-91j", "L-91k", "L-91l", "DURATION", "PHASE-ORBITS", "PHASE-GENERAL", "SYNTHESIS", "BREAKTHROUGH", "TWO-AGES", "RESERVOIR-LIMIT", "RESERVOIR-READ", "ADVANCE", "X:sealed_dephasing:theorem"])
def test_deleting_a_requirement_invalidates_inventory(key):
    items = gate.inventory(gate.ROOT)
    del items[key]
    with pytest.raises(ValueError, match="Inventory changed"):
        gate.validate(gate.ROOT, items, {})


def test_narrowed_goal_and_stale_evidence_are_refused():
    items = gate.inventory(gate.ROOT)
    items["RETURN-44"] = replace(items["RETURN-44"], scope="Check one example")
    with pytest.raises(ValueError, match="Inventory changed"):
        gate.validate(gate.ROOT, items, {})
    replay = gate.REVIEWS["REPLAY"]
    changed = replace(replay, files={**replay.files, gate.SETTLE: "0" * 64})
    with pytest.raises(ValueError, match="evidence changed"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), {"REPLAY": changed})


def test_open_is_allowed_for_inventory_but_blocks_completion():
    assert gate.check(gate.ROOT, {}, "status") == 0
    assert gate.check(gate.ROOT, {}, "require") != 0


def test_existing_theorem_name_cannot_close_a_proof():
    items = gate.inventory(gate.ROOT)
    review = replace(gate.REVIEWS["REPLAY"], scope_digest=gate.digest(items["L-T35"].scope),
                     files={gate.MAP: "0" * 64})
    with pytest.raises(ValueError, match="both written proofs"):
        gate.validate(gate.ROOT, items, {"L-T35": review})


def test_late_compiler_error_after_last_assumption_fails(tmp_path):
    # Emulate a compiler which reports every expected result, then exits 1.
    compiler = tmp_path / "coqc"
    compiler.write_text("""#!/bin/sh
if [ "$1" = ch22_toll.v ] || [ "$1" = UniversalCertificationCost.v ]; then exit 0; fi
sed -n 's/^Print Assumptions .*/Closed under the global context/p' "$1"
exit 1
""")
    compiler.chmod(0o755)
    result = subprocess.run(
        ["sh", gate.SETTLE], cwd=gate.ROOT, capture_output=True, text=True,
        env={**os.environ, "PATH": str(tmp_path) + os.pathsep + os.environ["PATH"]},
    )
    assert result.stderr.count("Closed under the global context") == 24
    assert result.returncode != 0


def test_one_square_requires_an_extra_copy_tick():
    assert [chain_table(1, 1, 0, goal)[0] for goal in ("slot", "move", "copy")] == [1, 2, 3]


def test_mixed_rows_cannot_bypass_math_review_or_lose_a_clause():
    items = gate.inventory(gate.ROOT)
    for key in ("L-9b", "L-48c", "L-73b", "L-110e", "L-T2"):
        assert items[key].track == "Proof"
    row = items["L-73b"]
    items["L-73b"] = replace(row, scope=row.scope.replace("shown", "checked"))
    with pytest.raises(ValueError, match="Inventory changed"):
        gate.validate(gate.ROOT, items, {})


@pytest.mark.parametrize("result", [None, False, "L-T35"])
def test_silent_or_misassigned_replay_fails(result):
    review = replace(gate.REVIEWS["REPLAY"], replay=lambda root: result)
    with pytest.raises(ValueError, match="did not confirm"):
        gate.check(gate.ROOT, {"REPLAY": review}, "replay")


def test_repinning_cannot_erase_previous_obligations():
    """CI checks out full history. Compare IDs even after a legitimate digest update."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=gate.ROOT, text=True)

    current = gate.inventory(gate.ROOT)
    revisions = git("rev-list", "--first-parent", "HEAD", "--", gate.INDEX, gate.MAP, "scripts/check_closure.py")
    # Read every revision through one Git process. A separate process
    # per blob used up the test deadline on a busy runner. Read exactly
    # the advertised size so a newline in the text cannot end a record.
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=gate.ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as batch:
        def read_object(name, expected):
            batch.stdin.write((name + "\n").encode())
            batch.stdin.flush()
            _, kind, size = batch.stdout.readline().split()
            assert kind == expected, name
            content = batch.stdout.read(int(size))
            assert len(content) == int(size) and batch.stdout.read(1) == b"\n"
            return content

        def blob_text(name):
            return read_object(name, b"blob").decode()

        def tex_blobs(rev, directory):
            # Use the same batch for directory listings. Each Git tree entry
            # is mode, space, name, NUL, raw object ID (SHA-1 or SHA-256).
            tree = read_object(f"{rev}:{directory}", b"tree")
            width = len(rev) // 2
            start = 0
            while start < len(tree):
                end = tree.index(b"\0", start)
                _, name = tree[start:end].split(b" ", 1)
                start = end + 1 + width
                assert start <= len(tree), (rev, directory)
                if name.endswith(b".tex"):
                    yield f"{directory}/{os.fsdecode(name)}", tree[end+1:start].hex()

        examined = set()
        for rev in revisions.splitlines():
            index = blob_text(f"{rev}:{gate.INDEX}")
            if "<!-- obligations:start -->" not in index:
                break  # Editions before the register.
            table = index.split("<!-- obligations:start -->")[1].split("<!-- obligations:end -->")[0]
            prior = set()
            for row in table.splitlines()[3:]:
                if not row.startswith("| "):
                    continue
                key, track, _, scope = (cell.strip() for cell in row.strip("|").split("|"))
                prior.add(key)
                assert current[key].scope == scope, f"Preserve {rev} {key}. Add a clarification separately."
                assert current[key].track == track
            for row in blob_text(f"{rev}:{gate.MAP}").splitlines():
                if not row.startswith("| ") or row.startswith("| #"):
                    continue
                cells = row.split("|")
                key = "L-" + cells[1].strip()
                prior.add(key)
                if re.search(r"\b(shown|proved here|draft proof)\b", cells[4], re.I):
                    assert current[key].track == "Proof", f"Math demoted since {rev}: {key}"
            # Most statement files stay unchanged across editions. Read each blob once.
            for directory in ("monograph", "research/papers"):
                for path, blob in tex_blobs(rev, directory):
                    if (path, blob) not in examined:
                        prior.update(gate.statements(path, blob_text(blob)))
                        examined.add((path, blob))
            assert prior <= current.keys(), f"Obligations lost from {rev}: {prior - current.keys()}"
    assert batch.returncode == 0


def test_construction_samples_cannot_replace_the_general_bound():
    items = gate.inventory(gate.ROOT)
    with pytest.raises(ValueError, match="prerequisite"):
        gate.validate(gate.ROOT, items, {"L-93a": gate.REVIEWS["L-93a"]})
    proof = gate.REVIEWS["LEVERS"]
    missing = replace(proof, files={p: h for p, h in proof.files.items() if p != gate.LEVERS})
    with pytest.raises(ValueError, match="missing formal"):
        gate.validate(gate.ROOT, items, {"LEVERS": missing})


@pytest.mark.parametrize("case", ["skip", "xfail", "xpass", "collection", "deselect", "collect-only", "pass"])
def test_required_replay_has_no_escape(tmp_path, case):
    import sys

    (tmp_path / "conftest.py").write_bytes((gate.ROOT / "tests/conftest.py").read_bytes())
    sources = {
        "skip": "def test_two(): pytest.skip('missing')",
        "xfail": "@pytest.mark.xfail\ndef test_two(): assert False",
        "xpass": "@pytest.mark.xfail\ndef test_two(): pass",
        "collection": "pytest.skip('missing', allow_module_level=True)",
        "deselect": "def test_two(): pass",
        "collect-only": "def test_two(): pass",
        "pass": "def test_two(): pass",
    }
    (tmp_path / "test_one.py").write_text("def test_one(): pass\n")
    (tmp_path / "test_two.py").write_text("import pytest\n" + sources[case] + "\n")
    args = ["--deselect", "test_two.py::test_two"] if case == "deselect" else []
    if case == "collect-only":
        args.append("--collect-only")
    result = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "--require-passes", *args],
        cwd=tmp_path, text=True, capture_output=True,
        env={**os.environ, "CI": "true", "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
             "PYTEST_ADDOPTS": ""},
    )
    report = result.stdout + result.stderr
    if case == "pass":
        assert result.returncode == 0 and "2 passed" in report, report
    elif case == "collect-only":
        assert result.returncode != 0 and "Required tests must execute" in report, report
    else:
        assert result.returncode != 0, report
        assert "must pass unconditionally" in report or "Required test deselected" in report, report


def test_evidence_must_still_match_after_replay(tmp_path):
    import shutil

    review = gate.REVIEWS["REPLAY"]
    for name in {gate.INDEX, gate.MAP, *review.files,
                 *(item.source for item in gate.inventory(gate.ROOT).values())}:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(gate.ROOT / name, target)

    def changed_during_check(root):
        (root / gate.SETTLE).write_text("# changed while running")
        return "REPLAY"

    with pytest.raises(ValueError, match="evidence changed"):
        gate.check(tmp_path, {"REPLAY": replace(review, replay=changed_during_check)}, "replay")


def test_readable_register_includes_every_scope_once(capsys):
    items = gate.inventory(gate.ROOT)
    assert gate.check(gate.ROOT, gate.REVIEWS, "markdown") == 0
    report = capsys.readouterr().out
    entries = report.split("\n### ")[1:]
    assert len(entries) == len(items)
    by_id = {entry.split(" · ", 1)[0]: entry for entry in entries}
    assert by_id.keys() == items.keys()
    for key, item in items.items():
        assert item.source in by_id[key]
        assert item.scope in by_id[key].replace("\n    ", "\n")
        expected = "Registered for replay" if key in gate.REVIEWS else "Awaiting review"
        assert expected in by_id[key].splitlines()[0]


def test_lid_example_cannot_substitute_for_lossless_proof():
    review = gate.REVIEWS["L-92a"]
    with pytest.raises(ValueError, match="prerequisite"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), {"L-92a": review})


def test_untitled_remarks_use_the_last_preceding_label():
    sample = r"""
    \begin{remark}Opening.\end{remark}
    \label{old}\label{near}
    \begin{remark}First.\end{remark}
    \begin{theorem}\label{result}Second.\end{theorem}
    \begin{remark}Third.\end{remark}
    \label{later}
    """
    assert list(gate.statements("example.tex", sample)) == [
        "X:example:remark-after-start", "X:example:remark-after-near",
        "X:example:result", "X:example:remark-after-result",
    ]


def test_claims_in_examples_and_remarks_get_their_own_reviews():
    sample = r"""
    \begin{definition}[Rule]\label{rule}\kind{chosen}Start on zero.\end{definition}
    \begin{remark}The second pull has to collide.\end{remark}
    \begin{example}[Second pull]A second pull reaches zero.\end{example}
    \begin{assumption}[Cold start]\kind{assumed}The dial is blank.\end{assumption}
    \begin{thesis}[Stability]\kind{thesis}The dial lasts.\end{thesis}
    \begin{remark}[An estimate]\kind{cited and shown}Two pulls suffice.\end{remark}
    """
    found = gate.statements("paper.tex", sample)
    assert {key: item.track for key, item in found.items()} == {
        "X:paper:rule": "Evidence",
        "X:paper:remark-after-rule": "Proof",
        "X:paper:second-pull": "Proof",
        "X:paper:cold-start": "Evidence",
        "X:paper:stability": "Evidence",
        "X:paper:an-estimate": "Proof",
    }


def test_room_review_requires_both_branches():
    items = gate.inventory(gate.ROOT)
    for key in ("L-92a", gate.BUDGET, gate.RESERVE, "L-92b", "L-92c", gate.PAPER_RESERVE):
        reviews = dict(gate.REVIEWS)
        del reviews[key]
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, reviews)


def test_room_replay_checks_all_real_dependencies():
    base = ("Axioms:\nClassicalDedekindReals.sig_forall_dec\n"
            "FunctionalExtensionality.functional_extensionality_dep\n")
    middle = base + "ClassicalDedekindReals.sig_not_dec\n"
    gate.check_real_assumptions(base + middle + base)
    for broken in (base + base, base * 3, base + middle + base + "new_axiom : False\n"):
        with pytest.raises(ValueError, match="assumption report|Unexpected dependencies"):
            gate.check_real_assumptions(broken)


def test_tape_and_history_reviews_require_their_actual_proofs():
    items = gate.inventory(gate.ROOT)
    for key in ("L-117j", "L-117k", gate.GUARDS, gate.HISTORY, gate.EDITIONS):
        reviews = dict(gate.REVIEWS)
        del reviews[key]
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, reviews)


def test_handoff_needs_every_link():
    items = gate.inventory(gate.ROOT)
    for key in (gate.BARE_TOLL, "L-31", "L-32", "L-54", "L-55", "L-56", "L-57",
                "L-58", "L-63e", "L-63f"):
        reviews = dict(gate.REVIEWS)
        del reviews[key]
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, reviews)


def test_deadline_proof_requires_all_three_plays_and_prices():
    items = gate.inventory(gate.ROOT)
    for key in ("REPLAY", "SET-A", "SET-B", "L-T14", "L-T18", "SET-C"):
        reviews = dict(gate.REVIEWS)
        del reviews[key]
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, reviews)

@pytest.mark.parametrize("key,required", [
    ("SYNTHESIS", {"FRAME", "MIRROR", "PHASE-GENERAL"}),
    ("MEMORY", {"L-92c", "APPOINTMENT"}),
    ("L-91b", {"MEMORY"}),
    ("WIDTH", {"REFILL", "SYNTHESIS"}),
    ("MASKS", {"WIDTH"}),
    ("CARD-PAIR", {"MASKS"}),
    ("DURATION", {"CARD-PAIR"}),
    ("ADVANCE", {"SYNTHESIS"}),
    ("BREAKTHROUGH", {"SYNTHESIS", "ADVANCE"}),
])
def test_research_outcomes_cannot_reuse_the_reserve_review(key, required):
    items = gate.inventory(gate.ROOT)
    assert items[key].track == ("Evidence" if key == "ADVANCE" else "Proof")
    review = replace(gate.REVIEWS["FRAME"], scope_digest=gate.digest(items[key].scope))
    for dependency in required:
        partial = replace(review, requires=tuple(required - {dependency}))
        with pytest.raises(ValueError, match="missing research dependency"):
            gate.validate(gate.ROOT, items, {key: partial})
    reused = replace(review, requires=tuple(required),
                     files={path: digest for path, digest in review.files.items()
                            if path in {gate.BOOK, gate.SPEC, gate.MAP}})
    with pytest.raises(ValueError, match="distinct supporting evidence"):
        gate.validate(gate.ROOT, items, {key: reused})


def test_sealed_construction_is_bound_to_the_original_readout_and_both_editions():
    review = gate.REVIEWS["PHASE-CODE"]
    from research.frame.check_two_budgets import CONSTRUCTION
    sources = {f"research/frame/{name}.lean" for name in CONSTRUCTION}
    assert {"research/frame/Attain.lean", "research/frame/Guarantee.lean",
            "research/frame/Move.lean", "research/frame/Round.lean"} <= sources
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_lifetime.tex",
                      "research/frame/check_two_budgets.py", "tests/test_phase_lifetime.py",
                      f"{gate.LEAN}/ThieleBook/SealedMemory.lean"} <= review.files.keys()
    changed = dict(review.files)
    changed["research/frame/Attain.lean"] = gate.digest("unrelated theorem")
    with pytest.raises(ValueError, match="evidence changed"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT),
                      {"PHASE-CODE": replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_sealed_construction_fails_if_a_stage_fails(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.replay_phase_code(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.SealedMemory"]
    if stage >= 2:
        assert calls[1][-2:] == ["research/frame/check_two_budgets.py", "--construction"]
    if stage == 3:
        assert "--require-passes" in calls[2] and "--strict-backends" in calls[2]


def test_retained_parts_check_is_bound_to_measurement_and_ceiling():
    from research.frame.check_two_budgets import RETAINED
    review = gate.REVIEWS["PHASE-CUT"]
    assert {"Parallel", "Cut", "Margin", "Blend", "Fresh", "Charge",
            "Labels", "PairTest", "Joined"} <= set(RETAINED)
    sources = {f"research/frame/{name}.lean" for name in RETAINED}
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_lifetime.tex",
                      "research/frame/check_two_budgets.py", "tests/test_phase_lifetime.py",
                      f"{gate.LEAN}/ThieleBook/SealedMemory.lean"} <= review.files.keys()
    changed = dict(review.files)
    changed["research/frame/Charge.lean"] = gate.digest("assume entropy instead")
    with pytest.raises(ValueError, match="evidence changed"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT),
                      {"PHASE-CUT": replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_retained_parts_fails_if_a_stage_fails(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.replay_phase_cut(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.SealedMemory"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_two_budgets.py", "--retained"]


def test_reserve_includes_the_single_site_proof(monkeypatch):
    from research.frame.check_two_budgets import SITE, THEOREMS

    review = gate.REVIEWS["L-92c"]
    assert gate.RESERVE in review.requires
    assert {"Bend", "Arc", "Shape", "Edge", "Site", "Linked"} <= set(SITE)
    assert {"sealed_memory", "supplies", "one_pair_reserve"} <= set(THEOREMS["Linked"])
    sources = {f"research/frame/{name}.lean" for name in SITE}
    assert sources | {"monograph/dephasing_resolvent.tex", "research/frame/check_two_budgets.py",
                      f"{gate.LEAN}/ThieleBook/LastLayer.lean"} <= review.files.keys()

    def fail_site(command, **kwargs):
        assert command[1:] == ["research/frame/check_two_budgets.py", "--site"]
        assert kwargs["check"] is True
        raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", fail_site)
    with pytest.raises(subprocess.CalledProcessError):
        review.replay(gate.ROOT)


def test_lifetime_review_requires_both_bounds_and_the_unrestricted_comparison():
    from research.frame.check_two_budgets import THEOREMS

    key = "PHASE-GENERAL"
    review = gate.REVIEWS[key]
    assert set(review.requires) == {"PHASE-CUT", "PHASE-CODE"}
    sources = {f"research/frame/{name}.lean" for name in THEOREMS}
    assert {"Uniform", "Charge", "Attain", "Lifetime", "Positive", "Smooth"} <= THEOREMS.keys()
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_lifetime.tex",
                      "research/frame/check_two_budgets.py", "tests/test_phase_lifetime.py",
                      "tests/test_phase_orbits.py", f"{gate.LEAN}/ThieleBook/SealedMemory.lean",
                      "research/frame/phase_orbits.md"} <= review.files.keys()
    items = gate.inventory(gate.ROOT)
    for missing in review.requires:
        partial = {k: gate.REVIEWS[k] for k in review.requires if k != missing}
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, {**partial, key: review})
    for module in ("Uniform", "Lifetime"):
        changed = dict(review.files)
        changed[f"research/frame/{module}.lean"] = gate.digest("commuting inputs only")
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, key: replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_sealed_lifetime_requires_combined_replay(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.replay_phase_general(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_two_budgets.py"]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_phase_lifetime.py",
                "tests/test_phase_orbits.py"} <= set(calls[2])


def test_shared_comparison_keeps_both_models_and_its_own_proof():
    from research.frame.check_two_budgets import BRIDGE, CARDS, CLOCKS, THEOREMS

    items = gate.inventory(gate.ROOT)
    common = gate.REVIEWS["SYNTHESIS"]
    mirror = gate.REVIEWS["MIRROR"]
    assert {"Axes", "Reflect", "Series", "Fixed", "Cost", "Transfer",
            "Words", "Record", "Shortage", "Uniform"} <= set(BRIDGE)
    assert {"Alarm", "Schedule", "Clocks"} <= CLOCKS.keys()
    assert {"FRAME", "MIRROR", "PHASE-GENERAL"} <= set(common.requires)
    for review, modules in ((mirror, BRIDGE), (common, (*THEOREMS, *CARDS, *CLOCKS))):
        assert {f"research/frame/{name}.lean" for name in modules} <= review.files.keys()
        assert {gate.BOOK, gate.MAP, gate.SPEC, "monograph/phase_lifetime.tex",
                "tests/test_card_record.py", "research/frame/check_two_budgets.py"} <= review.files.keys()
    shared_only = replace(common, files={**mirror.files, items["SYNTHESIS"].source:
                                         common.files[items["SYNTHESIS"].source]})
    with pytest.raises(ValueError, match="distinct supporting evidence"):
        gate.validate(gate.ROOT, items, {**gate.REVIEWS, "SYNTHESIS": shared_only})
    for name in ("tests/test_alarm_schedule.py", "research/frame/Clocks.lean"):
        changed = replace(common, files={**common.files, name: gate.digest("two unrelated examples")})
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, "SYNTHESIS": changed})


@pytest.mark.parametrize("key,flag", [("MIRROR", "--bridge"), ("SYNTHESIS", "--synthesis")])
@pytest.mark.parametrize("stage", [1, 2, 3])
def test_comparison_replay_rejects_partial_success(monkeypatch, key, flag, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS[key].replay(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_two_budgets.py", flag]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_card_record.py",
                "tests/test_phase_lifetime.py"} <= set(calls[2])
        if key == "SYNTHESIS":
            assert "tests/test_alarm_schedule.py" in calls[2]


def test_orbit_route_requires_its_own_ceiling_construction_and_counterexample():
    from research.frame.check_orbits import CHECKS

    key = "PHASE-ORBITS"
    review = gate.REVIEWS[key]
    assert review.requires == ("PHASE-CODE",)
    assert "Lifetime" not in CHECKS
    assert "ceiling" in CHECKS["OrbitDrawers"]["Meet"].split()
    assert "example_fails" in CHECKS["OrbitException"]["TwoFlip"].split()
    assert "every" in CHECKS["OrbitVote"]["FourMix"].split()
    assert "asymptotic" in CHECKS["OrbitVote"]["FourAttain"].split()
    sources = {f"research/frame/{name}.lean" for name in CHECKS}
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_orbit.tex",
                      "research/frame/check_orbits.py", "tests/test_phase_lifetime.py",
                      "tests/test_phase_orbits.py", "tests/test_orbit_cards.py",
                      "research/frame/orbit_replay.md"} <= review.files.keys()
    items = gate.inventory(gate.ROOT)
    with pytest.raises(ValueError, match="prerequisite"):
        gate.validate(gate.ROOT, items, {key: review})
    for module in ("OrbitDrawers", "OrbitException", "OrbitVote"):
        changed = dict(review.files)
        changed[f"research/frame/{module}.lean"] = gate.digest("numerical examples only")
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, key: replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_orbit_replay_stops_at_each_failure(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.replay_phase_orbits(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_orbits.py"]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_phase_lifetime.py",
                "tests/test_phase_orbits.py", "tests/test_orbit_cards.py"} <= set(calls[2])


def test_refill_requires_the_same_reset_model_on_both_sides():
    from research.frame.check_refill import CHECKS, VOTES, PROTOCOL

    review = gate.REVIEWS["REFILL"]
    assert review.requires == ("PHASE-GENERAL",)
    modules = CHECKS | VOTES | PROTOCOL
    assert {"Refill", "Delivery", "NoteRoom", "OneReset", "ClearNote", "SaveNote",
            "RefillRun", "RefillSize"} <= modules.keys()
    sources = {f"research/frame/{name}.lean" for name in modules}
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_refill.tex",
                      "research/frame/check_refill.py", "tests/test_phase_refill.py",
                      "research/frame/refill.md"} <= review.files.keys()
    items = gate.inventory(gate.ROOT)
    with pytest.raises(ValueError, match="prerequisite"):
        gate.validate(gate.ROOT, items, {"REFILL": review})
    for module in ("Delivery", "ClearNote", "RefillRun", "RefillSize"):
        changed = dict(review.files)
        changed[f"research/frame/{module}.lean"] = gate.digest("conditional score only")
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, "REFILL": replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_refill_replay_requires_combined_proof(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS["REFILL"].replay(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_refill.py", "--both"]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_phase_lifetime.py",
                "tests/test_phase_refill.py"} <= set(calls[2])


def test_timing_scope_keeps_the_live_reading_and_the_quantum_limit():
    key = "APPOINTMENT"
    items = gate.inventory(gate.ROOT)
    review = gate.REVIEWS[key]
    assert "before decoding" in items[key].scope
    assert {gate.BOOK, gate.SPEC, gate.MAP, "monograph/appointment.tex",
            "research/frame/Appointment.lean", "tests/test_appointment.py"} <= review.files.keys()
    for name in ("monograph/appointment.tex", "research/frame/Appointment.lean"):
        changed = {**review.files, name: gate.digest("only deterministic schedules")}
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {key: replace(review, files=changed)})


@pytest.mark.parametrize("change", ["missing", "assumed", "extra"])
def test_timing_replay_rejects_damaged_reports(monkeypatch, change):
    reports = [f"'Appointment.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
               for name in ("outside", "fixed", "total", "limit")]
    if change == "missing":
        reports.pop()
    elif change == "assumed":
        reports[-1] = reports[-1].replace("Classical.choice", "sorryAx")
    else:
        reports.append("unexpected output")

    def run(command, **kwargs):
        assert kwargs["check"]
        assert command[0] == "lake"
        if command[1] == "build":
            assert command[2] == "ThieleBook.SealedMemory"
            return subprocess.CompletedProcess(command, 0)
        assert command[1:3] == ["env", "lean"]
        return subprocess.CompletedProcess(command, 0, "\n".join(reports))

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(ValueError, match="appointment proof reports"):
        gate.REVIEWS["APPOINTMENT"].replay(gate.ROOT)


def test_width_requires_both_models_and_an_actual_limit():
    from research.frame.check_width import CHECKS, VOTES, PROTOCOL, EXTRA

    review = gate.REVIEWS["WIDTH"]
    assert review.requires == ("REFILL", "SYNTHESIS")
    sources = {f"research/frame/{name}.lean" for name in CHECKS | VOTES | PROTOCOL | EXTRA}
    assert sources | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/phase_width.tex",
                      "research/frame/check_width.py", "research/frame/width.md",
                      "tests/test_phase_width.py"} <= review.files.keys()
    items = gate.inventory(gate.ROOT)
    for module in ("FairWidth", "WidthTest", "WidthClock", "WidthBell", "WidthLaw", "WidthLimit"):
        changed = dict(review.files)
        changed[f"research/frame/{module}.lean"] = gate.digest("finite examples alone")
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, "WIDTH": replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_width_replay_requires_limits_and_numerical_checks(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS["WIDTH"].replay(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_width.py"]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_alarm_schedule.py", "tests/test_phase_width.py",
                "tests/test_phase_refill.py"} <= set(calls[2])


def test_memory_checks_the_enlargement_and_the_original_matrix_bound():
    from research.frame.check_enlargement import CHECKS, SUPPLIES

    review = gate.REVIEWS["MEMORY"]
    modules = CHECKS | SUPPLIES
    assert {"Site", "Linked", "OneReset", "Wipe", "Flow", "Sheets"} <= modules.keys()
    files = {f"research/frame/{name}.lean" for name in modules}
    assert files | {gate.BOOK, gate.SPEC, gate.MAP, "monograph/dephasing_resolvent.tex",
                    "research/frame/enlargement.md", "research/frame/check_enlargement.py",
                    "tests/test_enlargement.py"} <= review.files.keys()
    items = gate.inventory(gate.ROOT)
    for path in ("Site", "Linked", "Wipe", "Flow", "Sheets"):
        changed = dict(review.files)
        changed[f"research/frame/{path}.lean"] = gate.digest("only the marginal")
        with pytest.raises(ValueError, match="evidence changed"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, "MEMORY": replace(review, files=changed)})


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_memory_replay_blocks_partial_checks(monkeypatch, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS["MEMORY"].replay(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_enlargement.py"]
    if stage == 3:
        assert {"--require-passes", "--strict-backends", "tests/test_appointment.py", "tests/test_enlargement.py",
                "tests/test_room_budget.py"} <= set(calls[2])

def test_memory_claim_separately_pins_ledger_evidence():
    from research.frame.check_memory import SOURCES

    claim = gate.REVIEWS["L-91b"]
    assert claim.requires == ("MEMORY",)
    assert {"monograph/checks/" + name for name in SOURCES} <= claim.files.keys()
    assert {"research/frame/check_memory.py", "tests/test_memory_reports.py",
            "monograph/checks/ch21_dephasing.py"} <= claim.files.keys()


@pytest.mark.parametrize("key,previous,row,section,program,case", [
    ("MASKS", "WIDTH", "91g", "mask_budget", "masks", "mask_budget"),
    ("CARD-PAIR", "MASKS", "91h", "card_to_pair", "card_to_pair", "card_to_pair"),
    ("DURATION", "CARD-PAIR", "91i", "days", "duration", "duration"),
])
def test_comparison_and_ledger_require_the_full_chain(key, previous, row, section, program, case):
    from research.frame.check_duration import BASE, FINISH, NUMBERS, TRANSFER, DURATION

    review = gate.REVIEWS[key]
    ledger = gate.REVIEWS["L-" + row]
    assert review.requires == (previous,)
    assert key in ledger.requires
    assert {"monograph/" + section + ".tex", f"research/frame/check_{program}.py",
            f"tests/test_{case}.py", gate.BOOK, gate.SPEC, gate.MAP} <= review.files.keys()
    assert "tests/test_book_ledger.py" in ledger.files
    needed = BASE | FINISH | NUMBERS
    if key != "MASKS":
        needed |= TRANSFER
    if key == "DURATION":
        needed |= DURATION
    evidence = set(review.files)
    pending = list(review.requires)
    while pending:
        parent = gate.REVIEWS[pending.pop()]
        evidence.update(parent.files)
        pending.extend(parent.requires)
    assert {f"research/frame/{name}.lean" for name in needed} <= evidence
    entries = dict(gate.REVIEWS)
    del entries[key]
    with pytest.raises(ValueError, match="prerequisite"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), entries)


@pytest.mark.parametrize("defect", ["missing conclusion", "extra assumption", "untrusted arithmetic"])
def test_million_day_check_rejects_incomplete_proofs(monkeypatch, tmp_path, defect):
    from research.frame import check_masks as masks

    seen = []

    def run(command, **kwargs):
        assert kwargs["check"]
        name = os.path.basename(command[-1]).removesuffix(".lean")
        seen.append(name)
        reports = [masks.expected(name, item) for item in masks.NUMBERS[name]]
        if name == "Million" and defect == "missing conclusion":
            reports = [line for line in reports if "Million.bounds" not in line]
        if name == "Million" and defect == "extra assumption":
            reports = [line.replace("Quot.sound", "Quot.sound, sorryAx") for line in reports]
        if name == "MaskIntegers" and defect == "untrusted arithmetic":
            reports = [line.replace("[propext]", "[propext, Lean.ofReduceBool]") for line in reports]
        return subprocess.CompletedProcess(command, 0, "\n".join(reports))

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(RuntimeError, match="Unexpected proof report"):
        masks.check(tmp_path, masks.NUMBERS)
    assert seen[-1] == ("MaskIntegers" if defect == "untrusted arithmetic" else "Million")


@pytest.mark.parametrize("row, dependencies, source, assertion", [
    ("91d", {"PHASE-GENERAL", "PHASE-ORBITS", "SYNTHESIS"}, "Lifetime", "sealed"),
    ("91e", {"REFILL", "L-91d"}, "RefillSize", "order"),
    ("91f", {"WIDTH", "L-91d"}, "WidthLimit", "leading"),
    ("91g", {"MASKS", "L-91f"}, "Million", "bounds"),
    ("91h", {"CARD-PAIR", "L-91g"}, "Bill", "least"),
    ("91i", {"DURATION", "L-91h"}, "ProxyCard", "copy"),
])
def test_memory_ledger_requires_predecessors_and_rejects_failed_recheck(
        monkeypatch, row, dependencies, source, assertion):
    claim = gate.REVIEWS["L-" + row]
    assert set(claim.requires) == dependencies
    assert f"research/frame/{source}.lean" in claim.files
    assert f"{source}.{assertion}" in gate.inventory(gate.ROOT)["L-" + row].scope

    def fail(command, **kwargs):
        assert kwargs["check"] is True
        assert {"--require-passes", "--strict-backends", "tests/test_book_ledger.py"} <= set(command)
        assert len([arg for arg in command if arg.startswith("tests/")]) > 1
        raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", fail)
    with pytest.raises(subprocess.CalledProcessError):
        claim.replay(gate.ROOT)


@pytest.mark.parametrize("key,script", [
    ("MASKS", "masks"), ("CARD-PAIR", "card_to_pair"), ("DURATION", "duration"),
])
def test_comparison_stops_if_compilation_fails(monkeypatch, key, script):
    commands = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        commands.append(command)
        if len(commands) == 2:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS[key].replay(gate.ROOT)
    assert commands[0] == ["lake", "build", "ThieleBook.LastLayer"]
    assert commands[1][1:] == [f"research/frame/check_{script}.py"]
    assert len(commands) == 2


@pytest.mark.parametrize("stage", [1, 2, 3])
def test_six_returns_requires_full_channel_and_the_same_decoder(monkeypatch, stage):
    from research.frame.check_two_budgets import THEOREMS

    row = gate.REVIEWS["L-91j"]
    assert row.requires == ("L-91d",)
    assert {f"research/frame/{mod}.lean" for mod in (*THEOREMS, "ReturnTest")} <= row.files.keys()
    assert {"monograph/six_returns.tex", "tests/test_six_returns.py",
            "research/frame/check_two_budgets.py"} <= row.files.keys()
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        row.replay(gate.ROOT)
    assert len(calls) == stage
    assert calls[0] == ["lake", "build", "ThieleBook.LastLayer"]
    if stage >= 2:
        assert calls[1][1:] == ["research/frame/check_two_budgets.py", "--returns"]
    if stage == 3:
        assert {"tests/test_book_ledger.py", "tests/test_six_returns.py",
                "--require-passes", "--strict-backends"} <= set(calls[2])


@pytest.mark.parametrize("change", ["missing", "extra", "assumption"])
def test_six_returns_rejects_changed_lean_reports(monkeypatch, change):
    from research.frame import check_two_budgets as checker

    modules = []

    def run(command, **kwargs):
        mod = command[-1].split("/")[-1].removesuffix(".lean")
        modules.append(mod)
        names = (("blocks", "send", "guarantee", "total", "average", "same", "mean", "lifetime")
                 if mod == "ReturnTest" else checker.THEOREMS[mod])
        rows = [f"'{mod}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
        if mod == "ReturnTest":
            if change == "missing":
                rows.pop()
            elif change == "extra":
                rows.append(rows[-1])
            else:
                rows[-1] = rows[-1].replace("Quot.sound", "sorryAx")
        return subprocess.CompletedProcess(command, 0, stdout="\n".join(rows))

    monkeypatch.setattr(subprocess, "run", run)
    monkeypatch.setattr("sys.argv", ["check_two_budgets.py", "--returns"])
    with pytest.raises(RuntimeError, match="Unexpected proof report for ReturnTest"):
        checker.main()
    assert modules == [*checker.THEOREMS, "ReturnTest"]


def test_paper_needs_the_matrix_lemma_and_the_joint_channel():
    from research.frame.check_two_budgets import SITE

    items = gate.inventory(gate.ROOT)
    proof = gate.REVIEWS[gate.PAPER_CLOCK]
    assert proof.requires == (gate.PAPER_SITE, "L-91b")
    for key in (gate.PAPER_SITE, gate.PAPER_CLOCK):
        assert {f"research/frame/{name}.lean" for name in SITE} | {
            gate.BOOK, gate.SPEC, gate.MAP, "monograph/dephasing_resolvent.tex",
            "research/papers/sealed_dephasing.tex", "tests/test_sealed_paper.py",
            "research/frame/check_two_budgets.py", f"{gate.LEAN}/ThieleBook/SealedMemory.lean",
        } <= gate.REVIEWS[key].files.keys()
    for key in proof.requires:
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, {k: v for k, v in gate.REVIEWS.items() if k != key})


@pytest.mark.parametrize("key,stage", [(gate.PAPER_SITE, 1), (gate.PAPER_SITE, 2),
                                       (gate.PAPER_SITE, 3), (gate.PAPER_CLOCK, 1)])
def test_paper_stops_on_a_failed_stage(monkeypatch, key, stage):
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS[key].replay(gate.ROOT)
    assert len(calls) == stage
    if key == gate.PAPER_SITE and stage >= 2:
        assert calls[1][1:] == ["research/frame/check_two_budgets.py", "--site"]
    if key == gate.PAPER_CLOCK or stage == 3:
        assert {"--strict-backends", "--require-passes"} <= set(calls[-1])
        assert any(arg.startswith("tests/test_sealed_paper.py::") for arg in calls[-1])


@pytest.mark.parametrize("key,case", [
    ("L-90", "test_even_columns_and_a_single_leak"),
    ("L-91", "test_full_range_and_coherent_inputs"),
])
def test_chairs_replay_covers_both_number_systems(monkeypatch, key, case):
    review = gate.REVIEWS[key]
    assert {"minimal/NoisyChairs.v", "minimal/QuantumChairs.v", "minimal/GibbsGap.v",
            "research/frame/Chairs.lean", "research/frame/check_chairs.py",
            "tests/test_chairs.py"} <= review.files.keys()
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == 2:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        review.replay(gate.ROOT)
    assert calls[0][1:] == ["research/frame/check_chairs.py"]
    assert "tests/test_chairs.py::" + case in calls[1]


@pytest.mark.parametrize("stage", [1, 2])
def test_entry_review_requires_both_channel_and_checks(monkeypatch, stage):
    row = gate.REVIEWS["L-91c"]
    assert {"research/frame/Entries.lean", "research/frame/check_entries.py",
            "research/frame/check_memory.py", "monograph/checks/ch21_dephasing_share.v",
            "tests/test_entries.py"} <= row.files.keys()
    calls = []

    def run(command, **kwargs):
        assert kwargs["check"] is True
        calls.append(command)
        if len(calls) == stage:
            raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(subprocess, "run", run)
    with pytest.raises(subprocess.CalledProcessError):
        row.replay(gate.ROOT)
    assert calls[0][-1] == "research/frame/check_entries.py"
    if stage == 2:
        assert {"--strict-backends", "--require-passes", "tests/test_entries.py",
                "tests/test_book_ledger.py"} <= set(calls[-1])


def test_reset_lever_and_grid_reviews_need_their_constructions():
    items = gate.inventory(gate.ROOT)
    for row, required in (("L-92", gate.RESET_PLACES), ("L-96", gate.RESET_PLACES),
                          ("L-93", gate.FINITE_LEVERS), ("L-98", gate.ENDLESS_LEVERS),
                          (gate.FINITE_LEVERS, gate.IDLE_TRAILS),
                          (gate.ENDLESS_LEVERS, gate.FINITE_LEVERS),
                          ("L-97", gate.GRID)):
        assert required in gate.REVIEWS[row].requires
        reviews = dict(gate.REVIEWS)
        del reviews[required]
        with pytest.raises(ValueError, match="prerequisite"):
            gate.validate(gate.ROOT, items, reviews)
    assert {"minimal/HeatOrRoom.v", "monograph/checks/ch21_room.v", "research/frame/Seats.lean",
            "research/frame/check_seats.py"} <= gate.REVIEWS[gate.RESET_PLACES].files.keys()
    assert {"monograph/checks/ch21_levers_general.v", "monograph/checks/ch21_levers_boxes.v",
            "research/frame/check_levers.py"} <= gate.REVIEWS[gate.IDLE_TRAILS].files.keys()
    assert set(gate.GRID_SOURCES) <= gate.REVIEWS[gate.GRID].files.keys()


@pytest.mark.parametrize("index", range(len(gate.GRID_SOURCES)))
def test_grid_requires_all_proof_reports(monkeypatch, index):
    seen = []

    def compile_proof(command, **kwargs):
        assert kwargs["check"] is True
        reports = (1, 1, 0, 8)[len(seen)]
        seen.append(command[-1])
        if len(seen) == index+1:
            reports = max(0, reports-1) if reports else 1
        return subprocess.CompletedProcess(command, 0, stdout="Closed under the global context\n"*reports)

    monkeypatch.setattr(subprocess, "run", compile_proof)
    with pytest.raises(ValueError, match="grid reports"):
        gate.replay_grid(gate.ROOT)
    assert len(seen) == index+1


@pytest.mark.parametrize("key", ["L-91k", "L-91l"])
def test_voting_claims_require_the_device_replay(key):
    reviews = dict(gate.REVIEWS)
    reviews[key] = replace(reviews[key], requires=())
    with pytest.raises(ValueError, match="missing voting proof replay"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), reviews)


@pytest.mark.parametrize("source,before,after", [
    ("monograph/second_vote.tex", "814282820021221671", "814282820021221670"),
    ("research/frame/ScoreRead.lean", "11/1000", "1/1000"),
    ("research/frame/AgeCases.lean", "succeeds q ε", "succeeds q 0"),
    ("research/frame/check_reservoir.py", '"measured", "separation"', '"measured"'),
])
def test_voting_replay_refuses_damaged_evidence(tmp_path, source, before, after):
    review = gate.REVIEWS["TWO-AGES"]
    for name in review.files:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((gate.ROOT / name).read_bytes())
    items = gate.inventory(gate.ROOT)
    gate.validate(tmp_path, items, {"TWO-AGES": review})
    path = tmp_path / source
    text = path.read_text()
    assert before in text
    path.write_text(text.replace(before, after))
    with pytest.raises(ValueError, match="evidence changed"):
        gate.validate(tmp_path, items, {"TWO-AGES": review})


def test_voting_stops_on_failure_before_counting_success(monkeypatch):
    calls = []

    def reject(command, **kwargs):
        assert kwargs["check"]
        calls.append(command)
        raise subprocess.CalledProcessError(1, command)

    monkeypatch.setattr(gate.subprocess, "run", reject)
    with pytest.raises(subprocess.CalledProcessError):
        gate.REVIEWS["TWO-AGES"].replay(gate.ROOT)
    assert len(calls) == 1
    assert calls[0][1:] == ["research/frame/check_reservoir.py"]


def test_odd_clock_needs_the_actual_path_comparison():
    from research.frame.check_duration import DURATION

    review = gate.REVIEWS["ODD-CLOCK"]
    assert {"DURATION", "L-91i"} <= set(review.requires)
    assert {"leak", "paths", "ceiling", "exact_time"} <= set(DURATION["OddClock"])
    assert "line" in DURATION["TwoSides"]
    for module in ("TwoSides", "OddClock"):
        assert f"research/frame/{module}.lean" in review.files
    entries = dict(gate.REVIEWS)
    entries["ODD-CLOCK"] = replace(review, requires=("L-91i",))
    with pytest.raises(ValueError, match="missing short-run proof replay"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), entries)


def test_mixed_delivery_keeps_both_directions_and_the_wider_claim_open(monkeypatch):
    review = gate.REVIEWS["L-91m"]
    assert {"monograph/mixed_delivery.tex", "research/frame/MixedPort.lean",
            "research/frame/MixedBasis.lean", "research/frame/check_mixed.py",
            "tests/test_mixed_delivery.py"} <= review.files.keys()
    assert "L-91m" in gate.RESEARCH_DEPENDENCIES["RESERVOIR-READ"]
    calls = []
    monkeypatch.setattr(gate.subprocess, "run", lambda cmd, **kw: calls.append(cmd))
    assert review.replay(gate.ROOT) == "L-91m"
    assert calls[0][-1] == "research/frame/check_mixed.py"
    assert {"tests/test_mixed_delivery.py", "tests/test_book_ledger.py"} <= set(calls[1])


def test_stopping_batch_has_an_individual_report_for_every_entry(tmp_path, monkeypatch):
    from research.frame import check_stopping as stops

    assert len(stops.CLAIMS) == 29
    assert "Stopping.membership" in stops.ROWS["3"]
    assert "Stopping.counted" in stops.SPEC["spec:run-fresh"]
    assert "Stopping.chair_price" in stops.ROWS["12"]
    assert stops.SPEC["spec:stop-slips"] == stops.ROWS["5"] | stops.ROWS["6"]
    assert "Stopping.no_gain" in stops.SPEC["spec:all-perm"]
    proof_set = set.union(*stops.CLAIMS.values())
    for key, names in stops.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert names and review.replay.key == key
        assert review.replay.script == "research/frame/check_stopping.py"
        assert set(stops.SOURCES.values()) | {stops.EXAMPLE, review.replay.script} <= review.files.keys()

    def fake(cmd, **kw):
        assert kw["check"]
        return subprocess.CompletedProcess(cmd, 0, answer)

    monkeypatch.setattr(stops.subprocess, "run", fake)
    for answer in ("", "Closed under the global context\n" * (len(proof_set)-1),
                   "Axioms: unchecked\n" * len(proof_set)):
        with pytest.raises(ValueError, match="Incomplete stopping"):
            stops.reports(tmp_path)


def test_price_and_window_replays_cover_the_boundaries(tmp_path, monkeypatch):
    from research.frame import check_prices as batch

    assert {"Passing.agreement", "Passing.incomparable", "Passing.instantiated"} <= batch.ROWS["70"]
    assert {"SixPrices.endpoints", "SixPrices.all_cards", "SixPrices.only_zero"} <= batch.ROWS["72"]
    assert "Passing.assemble" in batch.SPEC["carriers"]
    assert "SixPrices.only_zero" in batch.SPEC["ceiling-chooses"]
    assert "Prices.two_boxes" in batch.SPEC["smallest"]
    assert "Prices.no_toggle" in batch.SPEC["smallest"]
    assert "Prices.one_place" in batch.SPEC["coin-lift"]
    assert "Prices.working_witness" in batch.REMARKS["coin-lift"]
    assert "Prices.worst" in batch.SPEC["halving-piles"]
    assert "Landing.second_hidden" in batch.SPEC["two-computers"]
    assert {"Landing.exact_price", "Kernel.AxWindow.ax_window_no_exact_price"} <= batch.SPEC["clash-row"]
    assert "Landing.CounterViews.first_cup" in batch.SPEC["show-move"]
    assert "Landing.CounterViews.parity_prices" in batch.SPEC["show-move"]
    assert "Landing.tight" in batch.REMARKS["show-move"]
    assert "Landing.tight" in batch.ROWS["28"]
    assert "Landing.crush" in batch.ROWS["51"]
    for key, proofs in batch.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert proofs and review.replay.key == key
        assert review.replay.script == "research/frame/check_prices.py"
        assert set(batch.SOURCES.values()) | set(batch.EXAMPLES) <= review.files.keys()

    count = len(set.union(*batch.CLAIMS.values()))
    good = "Closed under the global context\n" * count

    def simulate(cmd, **kwargs):
        assert kwargs["check"]
        if cmd[0] == "coqc":
            return subprocess.CompletedProcess(cmd, 0, report)
        if cmd[0] == "coqchk":
            if fail_check:
                raise subprocess.CalledProcessError(1, cmd)
            return subprocess.CompletedProcess(cmd, 0)
        return subprocess.CompletedProcess(cmd, 0, examples)

    monkeypatch.setattr(batch.subprocess, "run", simulate)
    for report in ("", good.split("\n", 1)[1], good + "Axioms: hidden\n"):
        with pytest.raises(ValueError, match="Incomplete price"):
            batch.reports(tmp_path)
    report, fail_check = good, True
    with pytest.raises(subprocess.CalledProcessError):
        batch.reports(tmp_path)
    fail_check = False
    for examples in ("", "failures: 1", "failures: 0\nfailures: 1"):
        with pytest.raises(ValueError, match="Missing or failed"):
            batch.reports(tmp_path)

    examples = "failures: 0"
    with pytest.raises(ValueError, match="Chapter 19"):
        batch.reports(tmp_path)


def test_twelve_places_needs_kernel_and_actual_walk(monkeypatch):
    review = gate.REVIEWS["TREE-TWELVE"]
    directory = "research/uncomputation/tree_clock_tools/checked/"
    for name in ("Twelve.v", "ReadySplit12.v", "Compact12.v", "Final12.v",
                 "check_twelve.py", "twelve_slots.py", "peak_prices.py"):
        assert directory + name in review.files
    calls = []

    def simulate(cmd, **kwargs):
        assert kwargs["check"]
        calls.append(cmd)
        if len(calls) == fail_at:
            raise subprocess.CalledProcessError(1, cmd)
        return subprocess.CompletedProcess(cmd, 0)

    monkeypatch.setattr(gate.subprocess, "run", simulate)
    for fail_at in (1, 2):
        calls.clear()
        with pytest.raises(subprocess.CalledProcessError):
            review.replay(gate.ROOT)
        assert len(calls) == fail_at
        assert calls[0][1] == str(gate.ROOT / directory / "check_twelve.py")
    assert {"tests/test_wide_tree_cards.py", "tests/test_tree_ranks.py",
            "--strict-backends", "--require-passes"} <= set(calls[1])


def test_gate_replay_requires_exact_assumptions_and_kernel(tmp_path, monkeypatch):
    from research.frame import check_gates as batch

    assert {"Gates.strict_bill", "Gates.tight"} <= batch.SPEC["spec:standing"]
    assert "Gates.final_read" in batch.ROWS["58h"]
    assert "Gates.both_ends" in batch.ROWS["62"]
    assert "Gates.scrap" in batch.ROWS["63a"]
    for key, names in batch.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert names and review.replay.key == key
        assert review.replay.script == "research/frame/check_gates.py"
        assert set(batch.SOURCES.values()) <= review.files.keys()

    wanted = set.union(*batch.CLAIMS.values())
    closed = "Closed under the global context\n" * len(wanted)

    def simulate(cmd, **kwargs):
        assert kwargs["check"]
        if cmd[0] == "coqchk":
            assert set(cmd[2:]) == set(batch.SOURCES)
            raise subprocess.CalledProcessError(1, cmd)
        return subprocess.CompletedProcess(cmd, 0, stdout=output)

    monkeypatch.setattr(batch.subprocess, "run", simulate)
    for output in ("", closed.replace("Closed under the global context", "Axioms", 1)):
        with pytest.raises(ValueError):
            batch.reports(tmp_path)
    output = closed
    with pytest.raises(subprocess.CalledProcessError):
        batch.reports(tmp_path)
    statements = (tmp_path / "Reports.v").read_text().splitlines()[1:]
    assert statements == [f"Print Assumptions {name}." for name in sorted(wanted)]


def test_shared_files_are_read_once_per_pass_but_checked_for_each_claim(monkeypatch):
    from pathlib import Path

    items = gate.inventory(gate.ROOT)
    reviews = {k: gate.REVIEWS[k] for k in ("L-58a", "L-58b")}
    read = Path.read_bytes
    calls = []

    def observe(path):
        calls.append(path)
        return read(path)

    monkeypatch.setattr(Path, "read_bytes", observe)
    gate.validate(gate.ROOT, items, reviews)
    book = gate.ROOT / gate.BOOK
    assert calls.count(book) == 1
    second = reviews["L-58b"]
    reviews["L-58b"] = replace(second, files={**second.files, gate.BOOK: "0" * 64})
    with pytest.raises(ValueError, match="L-58b: evidence changed"):
        gate.validate(gate.ROOT, items, reviews)
    assert calls.count(book) == 2


def test_reject_edit_during_shared_read(tmp_path, monkeypatch):
    from pathlib import Path

    items = gate.inventory(gate.ROOT)
    review = gate.REVIEWS["L-58b"]
    for name in review.files:
        target = tmp_path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((gate.ROOT / name).read_bytes())
    read = Path.read_bytes

    def edit(path):
        data = read(path)
        if path == tmp_path / gate.BOOK:
            path.write_bytes(data + b"changed")
        return data

    monkeypatch.setattr(Path, "read_bytes", edit)
    with pytest.raises(ValueError, match="changed during validation"):
        gate.validate(tmp_path, items, {"L-58b": review})


def test_count_replay_checks_all_reports_kernel_and_examples(tmp_path, monkeypatch):
    from research.frame import check_counts as batch

    assert "CheckedWrites.established" in batch.SPEC["sorter-copier"]
    assert "CheckedWrites.wrong" in batch.ROWS["33"]
    assert "CountQuestions.two_blocks" in batch.SPEC["question-split"]
    assert {"CountRuns.repeat_cost", "CountRuns.clock_pays"} <= batch.SPEC["clock"]
    assert "CountQuestions.old_key" in batch.REMARKS["grouping"]
    assert "L-27" in gate.REVIEWS["X:thiele_machine_math_spec:spec:two-climb"].requires
    assert "CountRuns.endless" in batch.ROWS["40"]
    assert "CountQuestions.lose" in batch.ROWS["43"]
    assert "CountQuestions.capacity" in batch.ROWS["44"]
    assert "CountRuns.board" in batch.SPEC["no-wait"]
    check_coq_batch(batch, tmp_path, monkeypatch)


def test_cup_replay_checks_moves_start_and_chances(tmp_path, monkeypatch):
    from research.frame import check_cups as batch

    assert {"MoveCups.factor", "MoveCups.whole_run", "MoveCups.must_reach",
            "MoveCups.cup_box", "MoveCups.clean"} <= batch.ROWS["48"]
    assert {"MoveCups.surcharge", "MoveCups.random_boxes", "MoveCups.chances",
            "Kernel.Surcharge.ax_surcharge_total"} <= batch.ROWS["49"]
    assert "MoveCups.in_step" in batch.SPEC["toggle-timestamp"]
    assert "MoveCups.no_return" in batch.SPEC["history-cup"]
    check_coq_batch(batch, tmp_path, monkeypatch)


def test_peeling_replay_checks_every_scope(tmp_path, monkeypatch):
    from research.frame import check_peeling as batch

    assert batch.CLAIMS["X:thiele_machine_math_spec:spec:counter-not-heat"] == batch.SPEC["calibrated"]
    assert "ch16_the_next_level.InsideSpace.peel" in batch.SPEC["peeling"]
    assert "HistoryChecks.empty_counter" in batch.SPEC["finite-counter"]
    assert "HistoryChecks.eight_exact" in batch.ROWS["100"]
    assert "Kernel.NecFRepeat.nec_f_orbit_merges_visited" in batch.ROWS["95"]
    assert "HistoryChecks.parked_count" in batch.SPEC["parked"]
    check_coq_batch(batch, tmp_path, monkeypatch)


def check_coq_batch(batch, tmp_path, monkeypatch):
    for key, names in batch.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert names and review.replay.key == key
        assert review.replay.script == str(Path(batch.__file__).relative_to(gate.ROOT))
        assert set(batch.SOURCES.values()) | set(batch.EXAMPLES) <= review.files.keys()

    wanted = set.union(*batch.CLAIMS.values()) | getattr(batch, "FIVE_BRIDGE", set())
    closed = "Closed under the global context\n" * len(wanted)

    def run(cmd, **kw):
        assert kw["check"]
        if cmd[0] == "coqc":
            output = closed if failure != "assumptions" else closed + "Axioms: extra\n"
        elif cmd[0] == "coqchk":
            assert all(name[:-2].replace("/", ".") in cmd for name in batch.SOURCES)
            if failure == "kernel":
                raise subprocess.CalledProcessError(1, cmd)
            output = ""
        else:
            output = "failures: 0 []\n" if cmd[-1].endswith((
                "ch21_keeping.py", "ch23_shown.py", "ch23_what_a_run_computes.py", "ch23_record_beside.py")) else "failures: 0\n"
            if cmd[-1].endswith(batch.EXAMPLES[-1]) and failure == "example":
                output += "failures: 1\n"
        return subprocess.CompletedProcess(cmd, 0, stdout=output)

    monkeypatch.setattr(batch.subprocess, "run", run)
    for failure in ("assumptions", "kernel", "example"):
        with pytest.raises(subprocess.CalledProcessError if failure == "kernel" else ValueError):
            batch.reports(tmp_path)
    failure = None
    assert batch.reports(tmp_path) == list(batch.CLAIMS)
    assert (tmp_path / "Reports.v").read_text().splitlines()[1:] == [
        f"Print Assumptions {name}." for name in sorted(wanted)]


def test_strip_replay_requires_word_and_board_proofs(tmp_path, monkeypatch):
    from research.frame import check_strips as batch

    assert "DeadlineChecks.two_per_link" in batch.CLAIMS["L-T15"]
    assert "GraphBudget.live_budget" in batch.SPEC["anygraph"]
    assert "GraphBudget.restrict_square" in batch.SPEC["fold"]
    assert "GraphBudget.clock_bridge" in batch.ROWS["T25"] & batch.ROWS["T25b"]
    assert "ch22_toll.StripMeter.strip_price" in set.union(*batch.ROWS.values())
    assert "ch22_tree_floors.root_touch_and_time" in batch.ROWS["T34"]
    assert "ch22_tree_floors.tree_clean_floor" in batch.ROWS["T34"]
    assert "WordChecks.concrete_wall" in batch.SPEC["mixing-play"]
    assert "BoardChecks.ceiling" in batch.ROWS["T32"]
    assert "BoardChecks.reconstruction" in batch.SPEC["mixing-wall"]
    assert "StripChecks.pace_budget" in batch.SPEC["pacewall"]
    assert "StripChecks.at_pace" in batch.ROWS["T6"]
    assert {"Gap.gap", "Gap.piece", "StripChecks.pace_budget"} <= batch.ROWS["T7"]
    assert {"Orders.eight", "ch22_toll.a_sorting_network_has_the_halvings"} <= batch.ROWS["T17"]
    assert batch.CLAIMS["X:room_time_erasure:thm:floors"] == batch.ROWS["T34"]
    assert {"ch22_tree_floors.reach_floor", "ch22_tree_floors.clean_floor"} <= batch.ROWS["T34"]
    assert batch.SPEC["wide-reading"] >= batch.ROWS["T12"] | batch.ROWS["T17"] | batch.SPEC["wide"]
    assert "Orders.least" in batch.SPEC["sorting-floor"]
    assert gate.REVIEWS["X:thiele_machine_math_spec:spec:sorting-floor"].requires == (
        "X:thiele_machine_math_spec:spec:question-tree",)
    for theorem in ("cut", "lone", "timelaw", "prices"):
        assert batch.CLAIMS["X:room_time_erasure:spec:" + theorem] == batch.SPEC[theorem]
    check_coq_batch(batch, tmp_path, monkeypatch)


def test_composition_replay_checks_both_table_rules_and_both_shelf_directions(tmp_path, monkeypatch):
    from research.frame import check_composition as batch

    assert "Closing.single_entry" in batch.SPEC["turing-marks"]
    assert "Closing.other_entries" in batch.SPEC["blind-turing"]
    assert "Closing.raises_on_first" in batch.ROWS["110"]
    assert "Closing.branching" in batch.SPEC["branch-choice"]
    assert "Closing.diary_witness" in batch.SPEC["branch-run"]
    assert {"Closing.either_replay", "ch16_the_next_level.Compose.runs_go_one_way",
            "ch16_the_next_level.Compose.the_pair_on_the_pair_never_does"} <= batch.ROWS["111f"]
    check_coq_batch(batch, tmp_path, monkeypatch)


def test_scan_results_separate_real_and_finite_assumptions():
    from research.frame import check_scans as batch

    real = "Axioms:\n" + "".join(f"{name} : P\n" for name in sorted(batch.REALS))
    closed = "Closed under the global context\n"
    models = len(batch.ONE + batch.MANY)
    total = models + len(batch.FINITE)
    output = real * models + closed * len(batch.FINITE)
    assert len(batch.verify(output)) == total
    for bad in (output + closed, output[:-len(closed)], output.replace(closed, real, 1),
                output.replace(real, closed, 1), output.replace("Axioms:", "Axioms:\nlocal : P", 1)):
        with pytest.raises(ValueError):
            batch.verify(bad)
    assert "TwoSeats.exact_two" in batch.CLAIMS["L-T31b"]
    assert set(batch.CLAIMS["SCAN"]) == set(batch.ONE + batch.MANY + batch.FINITE)
    assert {"Profile.actual_passes", "Profile.exact_scan"} <= set(batch.FINITE)
    for key, results in batch.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert review.replay.key == key and review.replay.script == "research/frame/check_scans.py"
        assert results and set(results) <= set(batch.verify(output))
        assert set(batch.SOURCES.values()) | {
            batch.EXAMPLE, review.replay.script, "monograph/repeated_passes.tex",
            "research/papers/room_time_erasure.tex"} <= review.files.keys()
    rows = [f"W={w}  n={n}  result" for w, stop in [(2, 9), (4, 10)] for n in range(1, stop)]
    text = "\n".join(rows + ["sizes searched to the end: 17", "failures: 0"])
    batch.check_examples(text)
    for bad in (text.replace("W=4  n=8", "W=4  n=7"), text.split("\n", 1)[1], text + "\nfailures: 1"):
        with pytest.raises(ValueError):
            batch.check_examples(bad)


def test_chapter_18_proofs_and_examples_must_both_replay():
    from research.frame import check_desk as desk

    assert "Desk.collision" in desk.CLAIMS["L-66"]
    assert any(name.endswith("the_world_can_change_between_the_check_and_the_commit")
               for name in desk.CLAIMS["L-67"])
    for key, proofs in desk.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert proofs and review.replay.key == key
        assert review.replay.script == "research/frame/check_desk.py"
        assert set(desk.SOURCES.values()) | {desk.EXAMPLE} <= review.files.keys()
    expected = set().union(*desk.CLAIMS.values())
    proof = "Closed under the global context\n"
    good = proof * len(expected)
    examples = "casper forks checked: 16384 + 158\nfailures: 0 []\n"
    desk.verify(good, expected, examples)
    for reports in (good[len(proof):], good + proof, good.replace(proof, "Axioms: hole\n", 1)):
        with pytest.raises(ValueError):
            desk.verify(reports, expected, examples)
    for output in ("", "failures: 0 []", examples + "failures: 1"):
        with pytest.raises(ValueError):
            desk.verify(good, expected, output)


def test_uniform_depth_needs_the_actual_channel_and_separate_states():
    from research.frame import check_signal

    items = gate.inventory(gate.ROOT)
    proof = gate.REVIEWS["RESERVOIR-LIMIT"]
    row = gate.REVIEWS["L-91p"]
    assert row.files == proof.files
    assert proof.requires == ("L-91o",)
    assert row.requires == ("RESERVOIR-LIMIT",)
    modules = [*check_signal.check_noise.REPORTS, *check_signal.BASE, *check_signal.SIGNAL]
    assert {f"research/frame/{m}.lean" for m in modules} <= proof.files.keys()
    assert {"monograph/reservoir_limit.tex", "research/frame/check_signal.py",
            "tests/test_reservoir_limit.py"} <= proof.files.keys()
    with pytest.raises(ValueError, match="missing full depth"):
        gate.validate(gate.ROOT, items, {**gate.REVIEWS, "L-91p": replace(row, requires=())})
    with pytest.raises(ValueError, match="distinct supporting"):
        gate.validate(gate.ROOT, items, {**gate.REVIEWS, "RESERVOIR-LIMIT": replace(
            proof, files={**gate.NOISE_EVIDENCE, items["RESERVOIR-LIMIT"].source: proof.files[items["RESERVOIR-LIMIT"].source]})})


def test_depth_batch_cannot_claim_a_missing_row(monkeypatch):
    calls = []

    def partial_result(command, **kwargs):
        assert kwargs["check"]
        calls.append(command)
        return subprocess.CompletedProcess(command, 0, "L-91o\nRESERVOIR-LIMIT\n")

    monkeypatch.setattr(gate.subprocess, "run", partial_result)
    batch = {}
    for key in ("L-91o", "RESERVOIR-LIMIT"):
        assert gate.REVIEWS[key].replay(gate.ROOT, batch) == key
    with pytest.raises(ValueError, match="L-91p: missing"):
        gate.REVIEWS["L-91p"].replay(gate.ROOT, batch)
    assert len(calls) == 1


def test_age_bound_requires_preparation_certificate_and_full_depth(monkeypatch):
    from research.frame import check_read

    items = gate.inventory(gate.ROOT)
    proof = gate.REVIEWS["L-91q"]
    assert proof.requires == ("L-91p",)
    assert "L-91q" in gate.RESEARCH_DEPENDENCIES["RESERVOIR-READ"]
    assert len(check_read.AGE_MODULES) == 120
    assert "AgeHistory" in check_read.AGE_MODULES
    assert {f"research/frame/{m}.lean" for m in check_read.AGE_MODULES} <= proof.files.keys()
    assert {"monograph/delivery_ages.tex", "research/frame/check_read.py",
            "tests/test_read_blocks.py", "tests/test_mixed_delivery.py"} <= proof.files.keys()
    with pytest.raises(ValueError, match="missing research dependency"):
        gate.validate(gate.ROOT, items, {**gate.REVIEWS, "L-91q": replace(proof, requires=())})

    calls = []

    def old_result(command, **kwargs):
        assert kwargs["check"]
        calls.append(command)
        return subprocess.CompletedProcess(command, 0, "L-91o\nRESERVOIR-LIMIT\nL-91p\n")

    monkeypatch.setattr(gate.subprocess, "run", old_result)
    cache = {}
    for key in ("L-91o", "RESERVOIR-LIMIT", "L-91p"):
        assert gate.REVIEWS[key].replay(gate.ROOT, cache) == key
    with pytest.raises(ValueError, match="L-91q: missing"):
        proof.replay(gate.ROOT, cache)
    assert len(calls) == 1


def test_entropy_bill_requires_full_channel_evidence_and_separate_replay():
    from research.frame import check_read

    proof = gate.REVIEWS["L-91r"]
    assert proof.requires == ("L-91q",)
    assert "L-91r" in gate.RESEARCH_DEPENDENCIES["RESERVOIR-READ"]
    assert {f"research/frame/{m}.lean" for m in check_read.MODULES} <= proof.files.keys()
    assert {"monograph/surviving_signs.tex", "research/frame/signed_reserve.md",
            "research/frame/SignHistory.lean", "research/frame/SignUniform.lean",
            "research/frame/SignExample.lean"} <= proof.files.keys()
    with pytest.raises(ValueError, match="L-91r: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_read.py": {"L-91q"}})


def test_judge_checker_separates_programs_observation_and_two_reader_proofs():
    from research.frame import check_judge as judge

    names = sorted(set().union(*judge.CLAIMS.values()))
    proof = "Closed under the global context\n"
    output = proof * len(names)
    example = "failures: 0\n"
    assert set(judge.verify(output, names, example)) == gate.JUDGE_SCOPES.keys()
    for key, claims in judge.CLAIMS.items():
        assert claims and gate.REVIEWS[key].replay.script == "research/frame/check_judge.py"
        for claim in claims:
            # A valid report on the remaining theorems cannot cover a missing one.
            smaller = [n for n in names if n != claim]
            assert key not in judge.verify(proof * len(smaller), smaller, example)
    for wrong in ("", output + proof, output.replace(proof, "Axioms: missing\n", 1)):
        with pytest.raises(ValueError):
            judge.verify(wrong, names, example)
    with pytest.raises(ValueError):
        judge.verify(output, names, "failures: 1\n")


def test_shortcut_bill_requires_unrounded_totals_and_both_proofs():
    from research.frame import check_requests as requests

    assert gate.REVIEWS["L-55b"].replay.script == "research/frame/check_requests.py"
    reports = [["Closed under the global context"] * n for n in (1, 12, 2)]
    log = """plain long way, average steps: 25992
door 1 wrong answers: 37564 average steps: 17027
door 2 wrong answers: 0 average steps: 22529
door 3 wrong answers: 0 average steps: 20082
door 4 wrong answers: 0 average steps: 17997
door 2 with editions that never run out, wrong answers: 0
door 4, most boxes any program used: 3
failures: 0 []
"""
    actual = requests.count()
    assert requests.verify(actual, reports, log) == "L-55b"
    a, quick, bad, peak = actual
    # A missing quick answer can be invisible after division by 20,000.
    assert (1000*a - 999*(quick[0]-1)) // 20000 == 17027
    with pytest.raises(ValueError):
        requests.verify((a, (quick[0]-1, *quick[1:]), bad, peak), reports, log)
    for wrong in (reports[:1], reports[::-1], [reports[0], reports[1][:1], reports[2]], reports[:2]):
        with pytest.raises(ValueError):
            requests.verify(actual, wrong, log)
    for wrong in (log.replace("37564", "0"), log.replace("failures: 0", "failures: 1")):
        with pytest.raises(ValueError):
            requests.verify(actual, reports, wrong)


def test_windows_require_all_49_reports_and_their_actual_assumptions():
    from research.frame import check_windows as window

    assert window.CLAIMS.keys() == gate.WINDOW_SCOPES.keys()
    reports = {name: window.expected(name) for group in window.CLAIMS.values() for name in group}
    assert len(reports) == 49
    output = "\n".join(reports.values())
    assert set(window.verify(output)) == gate.WINDOW_SCOPES.keys()
    for name, report in reports.items():
        for bad in ("", f"'Windows.{name}' depends on axioms: [sorryAx]", report + "\n" + report):
            with pytest.raises(ValueError, match="unexpected Lean reports"):
                window.verify(output.replace(report, bad).strip())
    for key, group in window.CLAIMS.items():
        review = gate.REVIEWS[key]
        assert group and review.replay == gate.BatchReplay("research/frame/check_windows.py", key)
        assert {"research/frame/Windows.lean", "research/frame/check_windows.py",
                gate.SPEC, gate.BOOK, gate.MAP} <= review.files.keys()
        with pytest.raises(ValueError, match="missing from"):
            review.replay(gate.ROOT, {review.replay.script: set(window.CLAIMS) - {key}})


def test_machine_bridges_pin_the_kernel_and_the_isolated_builder():
    helper = "research/uncomputation/tree_clock_tools/checked/certification.py"
    for row in gate.REVIEWS.values():
        files = row.files
        if any(name in files for name in (
                "monograph/checks/ch22_toll.v", "monograph/checks/ch22_tree_floors.v",
                "research/frame/CountRuns.v", "research/frame/CheckHistory.v",
                "research/frame/RoomBudget.v", "research/frame/Observations.v",
                "research/uncomputation/decomposition/graphs/Sink.v")):
            assert gate.CERTIFICATION_SOURCE in files
        if any(name.startswith("research/uncomputation/tree_clock_tools/checked/check")
               and name.endswith(".py") and "build_meter" in (gate.ROOT / name).read_text()
               for name in files):
            assert helper in files and gate.CERTIFICATION_SOURCE in files


def test_meter_replays_match_the_printed_clauses_and_exact_assumptions():
    from research.frame import check_counts, check_meter as meter

    key = meter.SPEC + "spec:potential"
    assert check_counts.CLAIMS[key] == check_counts.runs("potential_floor potential_ceiling")
    assert meter.LETTERS + ".extra_bit" in meter.CLAIMS["L-9b"] & meter.CLAIMS["L-48c"]
    assert meter.WATCH + ".watcher_bound" in meter.CLAIMS["L-27"] & meter.CLAIMS[meter.SPEC + "spec:certainty"]
    assert meter.WATCH + ".any_measure_price" in meter.CLAIMS[meter.SPEC + "spec:looking-scope"]
    assert meter.WIPE + ".a_swap_clears_it" in meter.CLAIMS["L-116"]
    for key in meter.CLAIMS:
        review = gate.REVIEWS[key]
        assert review.replay.key == key and review.replay.script == "research/frame/check_meter.py"
        assert set(meter.SOURCES.values()) | set(meter.EXAMPLES) <= review.files.keys()
        assert "monograph/repeated_letter_cost.tex" in review.files

    pure = "Closed under the global context\n"
    real = "Axioms:\n" + "".join(f"{a} : signature\n" for a in sorted(meter.REALS))
    names = sorted(set.union(*meter.CLAIMS.values()))
    output = "".join(pure if name in meter.PURE else real for name in names)
    meter.verify(output)
    for bad in (output + pure, output.replace(real, "", 1),
                output.replace(pure, real, 1), output.replace(real, pure, 1),
                output.replace(real, real + "LocalGuess : Prop\n", 1)):
        with pytest.raises(ValueError):
            meter.verify(bad)


def test_thermal_proofs_cover_full_fence_and_memory_cases():
    from research.frame import check_thermal as thermal

    claims = thermal.CLAIMS
    assert {"SmallPiles.pile_preimage", "SmallPiles.equal_second"} <= claims[thermal.SPEC + "raise-bits"]
    assert claims[thermal.SPEC + "settlement-counts"] == claims["L-107a"]
    assert thermal.device("every_scale returns_or_fresh") <= claims["L-80"]
    assert claims["L-80"] == claims[thermal.SPEC + "every-scale"]
    assert thermal.device("fixed_device") <= claims[thermal.SPEC + "some-input"]
    assert thermal.cases("contribution four_card_map") <= claims[thermal.SPEC + "per-state"]
    assert thermal.HEAT | thermal.COORDINATES <= claims["L-73b"]
    assert thermal.CONTROLS <= claims["L-73c"]
    assert thermal.RESET | thermal.LIMIT <= claims["L-73d"]
    assert claims["L-73d"] <= claims[thermal.SPEC + "thermal-floor"]
    assert thermal.UNITS | thermal.POSITIVE | claims["L-74"] <= claims[thermal.SPEC + "raise-heat"]
    assert {"monograph/heat_limit.tex", "monograph/heat_coordinates.tex"} <= gate.THERMAL_EVIDENCE.keys()
    assert thermal.cases("even_unique") <= claims[thermal.SPEC + "log-line"]
    assert thermal.proofs("NoisyVisits", "closed_finite even_step step_order_invariant collision_contract stationary_closed") <= claims[thermal.SPEC + "noisy"]
    assert thermal.proofs("NoisyVisits", "leaky_bound leaky_attained") <= claims[thermal.SPEC + "leaky-answer"]
    assert thermal.proofs("QuantumVisits", "ladder_unitary ladder_entry channel_support") <= claims[thermal.SPEC + "quantum"]
    assert gate.REVIEWS[thermal.SPEC + "quantum"].requires == ("L-91",)
    assert "monograph/leaky_answer.tex" in gate.REVIEWS[thermal.SPEC + "leaky-answer"].files
    assert thermal.cases("step_accounting_invariant") <= claims["L-79"]
    assert thermal.proofs("ch20_heat_floor_proof.HeatFloorProof",
                          "column_budget bath_support driver_support") <= claims["L-114d"]
    assert thermal.proofs("ch20_near_reset.ThermalSwap", "arbitrarily_small") <= set(thermal.NAMES)
    for key, required in claims.items():
        review = gate.REVIEWS[key]
        assert required and required <= set(thermal.NAMES)
        assert review.replay == gate.BatchReplay("research/frame/check_thermal.py", key)
        assert set(thermal.SOURCES.values()) | set(thermal.EXAMPLES) <= review.files.keys()


def test_thermal_replay_rejects_missing_extra_or_misplaced_assumptions():
    from research.frame import check_thermal as thermal

    closed = "Closed under the global context\n"
    classic = "Axioms:\nClassical_Prop.classic : signature\n"
    blocks = []
    for name in thermal.NAMES:
        allowed = thermal.allowed(name)
        blocks.append("Axioms:\n" + "".join(f"{a} : signature\n" for a in sorted(allowed))
                      if allowed else closed)
    output = "".join(blocks)
    thermal.verify(output)
    assert closed in blocks and classic in blocks
    for bad in (output + closed, output.replace(closed, "", 1),
                output.replace(classic, closed, 1), output.replace(closed, classic, 1),
                output.replace(classic, classic + "LocalGuess : Prop\n", 1)):
        with pytest.raises(ValueError):
            thermal.verify(bad)


def test_service_review_requires_the_live_restart_and_control_trials(monkeypatch):
    review = gate.REVIEWS["SERVICE"]
    assert {gate.BOOK, "tower/engine.py", "tower/receipt_service.py", "tower/receipts.md",
            "tower/examples/receipt_trials.py", "tower/examples/receipt_trials.json",
            "tests/test_service_delivery.py"} <= review.files.keys()
    seen = []
    monkeypatch.setattr(gate, "room_cases", lambda root, *nodes: seen.extend(nodes))
    assert review.replay(gate.ROOT) == "SERVICE"
    assert seen == ["tests/test_service_delivery.py"]


def test_compiler_review_requires_completed_comparison(monkeypatch):
    monkeypatch.setattr(gate, "room_cases", lambda *args: None)
    monkeypatch.setattr(gate.subprocess, "run", lambda *args, **kwargs:
                        subprocess.CompletedProcess(args, 0, stdout=""))
    with pytest.raises(ValueError, match="missing compiler replay result"):
        gate.REVIEWS["COMPILER"].replay(gate.ROOT)


def test_clock_and_tree_reviews_need_every_table_and_both_price_lists(tmp_path, monkeypatch):
    from research.frame import check_strips as batch

    assert {"ClockComparison.two_and_three", "ClockComparison.four",
            "ch22_mixexact.ClockLayers.four_clock_exact"} <= batch.CLAIMS["L-T30"]
    assert {"ClockComparison.first_split", "ch22_toll.five_penny_clock"} <= batch.FIVE_BRIDGE
    assert "ch22_toll.TriangleFive.tree_five_needs_a_mark" in batch.ROWS["T22"]
    assert "pace_groups.PaceExclusions.six_marks_excluded" in batch.ROWS["T27"]
    assert "Butterfly.two_sided" in batch.SPEC["wide"]
    assert len(batch.DISTANCES["tree"]) == 5
    for game, rows in batch.DISTANCES.items():
        for i in range(len(rows)):
            def missing(which, room):
                return rows[:i] + rows[i+1:] if which == game else batch.DISTANCES[which]
            monkeypatch.setattr(batch, "verify_extracted", missing)
            with pytest.raises(ValueError, match=game):
                batch.distances(tmp_path)


def test_parallel_replays_are_disjoint_complete_and_cannot_sign_off(monkeypatch, capsys):
    visits = []
    def record(key):
        def visit(root):
            visits.append(key)
            return key
        return visit
    entries = {key: replace(review, replay=record(key)) for key, review in gate.REVIEWS.items()}
    for part in gate.PARTITIONS:
        start = len(visits)
        with pytest.raises(ValueError, match="full replay"):
            gate.check(gate.ROOT, entries, "require", part)
        assert gate.check(gate.ROOT, entries, "replay", part) == 0
        assert "No closure verdict" in capsys.readouterr().out
        if part == "five":
            assert tuple(visits) == gate.FIVE_CLOCK
        if part == "reservoir":
            assert tuple(visits[start:]) == gate.RESERVOIR_JOB
        if part in gate.TREE_JOBS:
            assert visits[start:] == [gate.TREE_JOBS[part]]
    assert sorted(visits) == sorted(entries)
    entries[gate.FIVE_CLOCK[0]] = replace(entries[gate.FIVE_CLOCK[0]], requires=())
    with pytest.raises(ValueError, match="clock comparisons"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), entries)


def test_long_clock_partition_calls_mandatory_kernel_test(monkeypatch):
    calls = []
    monkeypatch.setattr(gate, "room_cases", lambda *args: calls.append(args))
    assert gate.replay_five_clock(gate.ROOT) == "L-T30b"
    assert calls == [(gate.ROOT, "tests/test_chapter22_closing.py::test_distance_certificate_is_accepted[five]")]
    assert gate.replay_clock_reading(gate.ROOT) == gate.FIVE_CLOCK[1]


def test_borrowed_counter_requires_every_closed_proof(monkeypatch):
    def short_report(args, **kwargs):
        assert args == ["coqc", "-q", "BorrowCounter.v"]
        return gate.subprocess.CompletedProcess(
            args, 0, stdout="Closed under the global context\n" * 7)

    monkeypatch.setattr(gate.subprocess, "run", short_report)
    with pytest.raises(ValueError, match="incomplete borrowed counter proof"):
        gate.replay_borrow_counter(gate.ROOT)


def test_direction_replays_the_selected_arrival_and_the_actual_reading():
    from research.frame import check_composition as batch
    spec = "X:thiele_machine_math_spec:spec:"
    exact = batch.SPEC["blindfold"]
    assert {"Direction.blindfold", "Kernel.AxThiele.history_lift_is_thiele",
            "Kernel.AxThiele.shadow_hides_history_reachable"} <= exact
    assert exact <= batch.SPEC["direction"]
    assert {gate.SETTLES, gate.LATE, spec + "blindfold"} <= set(
        gate.REVIEWS[spec + "direction"].requires)
    assert {"Direction.Listing.from_list", "Direction.Listing.no_complement",
            "Direction.eventual"} <= batch.SPEC["listing"]
    assert "Direction.Beta.collision" in batch.SPEC["lambda"]
    assert {"L-94f", "L-63e"} <= set(gate.REVIEWS["L-63d"].requires)


def test_dial_dependencies_are_checked_per_theorem():
    from research.frame import check_dials as batch

    closed = "Closed under the global context\n"
    real = "Axioms:\n" + "".join(n + "\n  : example\n" for n in sorted(batch.REAL))
    batch.check_reports("LengthTest", real * 4)
    batch.check_reports("ch19_the_dial", closed * 13)
    for text in (real * 3, real * 5, real * 3 + closed, real * 4 + "extra : False\n",
                 (real + "Classical_Prop.classic : extra\n") * 4):
        with pytest.raises(ValueError):
            batch.check_reports("LengthTest", text)
    with pytest.raises(ValueError):
        batch.check_reports("ch19_the_dial", closed * 12 + real)


def test_no_dome_verdict_after_a_failed_lean_check(monkeypatch):
    from research.frame import check_dials as batch
    calls = []
    monkeypatch.setattr(batch, "coq", lambda: calls.append("coq"))

    def run(cmd, **kwargs):
        assert kwargs["check"]
        calls.append(cmd[-1])
        if cmd[-1] == "ThieleBook/DomeMotion.lean":
            raise batch.subprocess.CalledProcessError(1, cmd)

    monkeypatch.setattr(batch.subprocess, "run", run)
    with pytest.raises(batch.subprocess.CalledProcessError):
        batch.replay()
    assert calls == ["coq", "ThieleBook.DomeMotion", "ThieleBook/DomeFlow.lean",
                     "ThieleBook/DomeMotion.lean"]
    for key in ("L-71b", "L-114b", "L-84b", "X:thiele_machine_math_spec:spec:continuum"):
        entry = gate.REVIEWS[key]
        assert set(batch.SOURCES.values()) <= entry.files.keys()
        assert entry.replay.key == key


def test_static_voting_and_fee_replay_pins_every_dependency():
    from research.frame import check_copies as batch
    for row in ("casper", "casper-examples", "gas-floor", "gas-arith", "base-fee"):
        key = "X:thiele_machine_math_spec:spec:" + row
        entry = gate.REVIEWS[key]
        assert entry.replay.key == key
        assert {batch.EXAMPLES, *batch.SOURCES.values(),
                "research/frame/check_copies.py"} <= entry.files.keys()
        assert batch.ROWS[row]
    names = ["CopyChecks.Weighted.one_third", "CopyChecks.Prices.storage"]
    real = "Axioms:\n" + "".join(f"{name} : R\n" for name in sorted(batch.REAL))
    closed = "Closed under the global context\n"
    batch.check_reports(names, real + closed)
    for reports in (closed, real * 2, real + closed * 2, closed + real,
                    real + "extra : False\n" + closed, closed * 2):
        with pytest.raises(ValueError):
            batch.check_reports(names, reports)


def test_replay_failure_is_annotated_without_swallowing_the_error(capsys):
    import json

    error = subprocess.CalledProcessError(2, ["coqc", "Example.v"])

    def fail(root):
        raise error

    review = replace(gate.REVIEWS["REPLAY"], replay=fail)
    with pytest.raises(subprocess.CalledProcessError) as exc:
        gate.check(gate.ROOT, {"REPLAY": review}, "replay")
    assert exc.value is error
    config = json.loads((gate.ROOT / ".github/ci-errors.json").read_text())
    matcher = next(m for m in config["problemMatcher"] if m["owner"] == "evidence-replay")
    line = capsys.readouterr().out.splitlines()[-1]
    assert re.fullmatch(matcher["pattern"][0]["regexp"], line)
    assert "at REPLAY" in line and "coqc" in line and "Example.v" in line


def test_orbit_diagnostic_keeps_exact_reports_and_compiler_status(capsys):
    from research.frame.check_orbits import verify_report

    expected = ["one", "two"]
    verify_report("Example", subprocess.CompletedProcess([], 0, "one\ntwo\n"), expected)
    for code, text in [(0, "one\n"), (0, "one\nwrong\n"), (0, "one\ntwo\nextra\n"),
                       (1, "one\ntwo\n"), (1, "one\nerror: bad proof\nmore\n")]:
        with pytest.raises(RuntimeError):
            verify_report("Example", subprocess.CompletedProcess([], code, text), expected)
        assert "error:" in capsys.readouterr().err


def test_orbit_patch_notice_cannot_supply_or_change_a_proof_report(capsys):
    from research.frame.check_orbits import LEAN, verify_report

    notice = (f"warning: quantumInfo: repository '{LEAN}/.lake/packages/quantumInfo' "
              "has local changes\n")
    theorem = "'Bend.scale' depends on axioms: [propext, Classical.choice, Quot.sound]"
    report = theorem + "\n"
    verify_report("Bend", subprocess.CompletedProcess([], 0, report, notice), [theorem])
    assert capsys.readouterr().err == notice
    for code, out, err in (
        (0, notice + report, ""), (0, "", notice), (1, report, notice),
        (0, report.replace("Quot.sound", "extra"), notice),
        (0, report, notice.replace("quantumInfo", "otherPackage")),
        (0, report, notice + "warning: unexpected\n"), (0, report, notice * 2),
    ):
        with pytest.raises(RuntimeError):
            verify_report("Bend", subprocess.CompletedProcess([], code, out, err), [theorem])


def test_reservoir_comparison_cannot_be_skipped():
    key = "RESERVOIR-READ"
    previous = ("L-91m", "L-91n", "L-91o", "L-91q", "L-91r", "L-91s", "L-91t")
    assert set(previous) | {"ADVANCE"} <= gate.RESEARCH_DEPENDENCIES[key]
    incomplete = replace(gate.REVIEWS["L-91r"], requires=previous)
    with pytest.raises(ValueError, match="missing research dependency"):
        gate.validate(gate.ROOT, gate.inventory(gate.ROOT), {key: incomplete})


def test_open_review_view_preserves_every_key_and_source_clause():
    from html import unescape
    from scripts import open_reviews as view

    html = view.render()
    items = gate.inventory(gate.ROOT)
    gone = gate.withdrawn(gate.ROOT, items)
    pending = {k: v for k, v in items.items() if k not in gate.REVIEWS and k not in gone}
    keys = re.findall(r"<strong>(.*?)</strong>", html)
    assert sorted(keys) == sorted(pending)
    plain = unescape(html)
    assert all(item.scope in plain for item in pending.values())
    prefix = "X:thiele_machine_math_spec:spec:"
    for name, label in (("pt-lost", "Nothing is ever lost"),
                        ("dephasing-rate", "Fresh paper at a rate"),
                        ("physical-ct", "The physical Church–Turing thesis for final answers")):
        key = prefix + name
        assert view.title(key, items[key].scope) == label
    for label in re.findall("<summary>(.*?)</summary>", html):
        assert label and not any(bad in label for bad in (r"\end{", r"\kind{", "] }", r"\ref{"))
    assert view.review_type("L-108a", items["L-108a"]) == "Citation"
    assert view.review_type("L-T24", items["L-T24"]) == "Proof"
    assert view.review_type("L-17", items["L-17"]) == "Belief"
    assert view.review_type("L-65", items["L-65"]) == "Proof"
    assert view.review_type(prefix + "slot", items[prefix + "slot"]) == "Definition"


def test_recipe_agrees_in_the_paper_and_specification():
    items = gate.inventory(gate.ROOT)
    assert (items["X:thiele_machine_math_spec:spec:recipe"].scope
            == items["X:room_time_erasure:spec:recipe"].scope)


def test_lean_replay_job_installs_its_own_coq_quantum_libraries():
    workflow = (gate.ROOT / ".github/workflows/ci.yml").read_text()
    job = workflow.split("\n  book-lean:", 1)[1].split("\n  dependencies:", 1)[0]
    setup = job.split("Check the completion register", 1)[0]
    packages = re.search(r"^ +packages: (.*)$", setup, re.M).group(1).split()
    assert {"coq", "libcoq-mathcomp-field", "libcoq-mathcomp-analysis"} <= set(packages)
    assert "all_field." in setup and "From mathcomp.analysis Require Import forms." in setup
    assert 'coqc -q -noglob "$RUNNER_TEMP/CheckImports.v"' in setup


def test_scope_checks_keep_distinct_sources_and_conditional_proofs(monkeypatch):
    from research.frame import check_scope_reviews as scope
    from research.frame import check_strips

    assert set(scope.replay()) == set(gate.SCOPE_ROWS)
    items = gate.inventory(gate.ROOT)
    for key in gate.SCOPE_ROWS:
        review = gate.REVIEWS[key]
        assert review.replay.key == key and review.replay.script in review.files
        assert "research/frame/scope_reviews.md" in review.files
        assert items[key].track == "Evidence"
    for name in (scope.PAPER, scope.SPEC + "recipe"):
        assert {"L-T14", "L-T18"} <= set(gate.REVIEWS[name].requires)
    assert {"BoardChecks.frozen_growth", "BoardChecks.empty_truncation",
            "ch22_mixexact.peel"} <= check_strips.SPEC["mix-read"]
    assert gate.REVIEWS[scope.SPEC + "mix-read"].requires == (scope.SPEC + "mix-walk",)
    items = gate.inventory(gate.ROOT)
    items[scope.PAPER] = replace(items[scope.PAPER], scope="simpler recipe")
    with pytest.raises(ValueError, match="recipe mismatch"):
        scope.strip(items)
    book = (gate.ROOT / gate.BOOK).read_text()
    with pytest.raises(ValueError, match="belief"):
        scope.beliefs(items, book.replace(" & belief & ", " & shown & "))
    with pytest.raises(ValueError, match="new use"):
        scope.beliefs(items, book + r"\ref{spec:measurement}")
    monkeypatch.setattr(scope, "pieces", lambda n, s, m: iter([0]))
    with pytest.raises(ValueError):
        scope.strip(gate.inventory(gate.ROOT))


def test_five_event_count_rejects_changed_cells_or_missing_qualifiers():
    from research.frame import check_copies

    book = (gate.ROOT / gate.BOOK).read_text()
    check_copies.check_table(book)
    for fragment in ("None across blocks", "Stake liable for conflicting votes",
                     "gas allowance is renewed each block", "Transparency & None",
                     "separate penalty for prolonged inactivity"):
        with pytest.raises(ValueError):
            check_copies.check_table(book.replace(fragment, "changed"))
    for key in gate.EVENT_ROWS:
        assert set(check_copies.SOURCES.values()) <= gate.REVIEWS[key].files.keys()
    assert "FiveEvents.table_exact" in check_copies.ROWS["five-count"]
    assert "FiveEvents.scope_matters" in check_copies.ROWS["copy-not-system"]
    assert "X:thiele_machine_math_spec:spec:five-count" in gate.REVIEWS["L-65"].requires


def test_progress_workflow_runs_every_partition_and_requires_all_results():
    workflow = (gate.ROOT / ".github/workflows/ci.yml").read_text()
    jobs = dict(re.findall(r"^  ([a-z-]+):\n((?:    .*\n|\n)+)", workflow, re.M))
    # The twelve-place proof has its own job, fed by two build stages.
    matrix = [part for part in gate.TREE_JOBS if part != "tree-12"]
    assert "partition: [" + ", ".join(matrix) + "]" in jobs["tree-replay"]
    needs = re.search(r"^    needs: \[(.+)\]$", jobs["verify-summary"], re.M)[1].split(", ")
    assert gate.replay_partition("FUTURE-ROW") == "book"
    assert "part: [" + ", ".join(gate.BOOK_PARTS) + "]" in jobs["book-lean"]
    assert "PART: ${{ matrix.part }}" in jobs["book-lean"]
    for name, part in (("five-register-replay", "five"), ("book-lean", '"$PART"'),
                       ("reservoir-replay", "reservoir"),
                       ("tree-replay", '"${{ matrix.partition }}"'),
                       ("tree-twelve", "tree-12")):
        assert name in needs
        assert f"--mode replay --partition {part}" in jobs[name]
    stages = ("tree-twelve-tables", "tree-twelve-compact", "tree-twelve")
    for earlier, later in zip(stages, stages[1:]):
        assert f"    needs: {earlier}\n" in jobs[later]
        assert f"          name: {earlier}\n" in jobs[earlier]
        assert f"          name: {earlier}\n" in jobs[later]
    assert "stage_twelve.py" in jobs[stages[0]] and "stage_twelve.py" in jobs[stages[1]]
    assert f'{gate.TREE_TWELVE_STAGES}="$RUNNER_TEMP/twelve" python scripts/check_closure.py' in jobs[stages[2]]
    missing = dict(gate.REVIEWS)
    del missing["TREE-TWELVE"]
    with pytest.raises(ValueError, match="incomplete tree registration"):
        gate.check(gate.ROOT, missing, "replay", "tree-12")


def test_book_parts_cover_every_review_and_keep_shared_replays_together():
    parts = {key: gate.replay_partition(key) for key in gate.REVIEWS}
    assert set(parts.values()) <= set(gate.PARTITIONS)
    assert set(gate.BOOK_PARTS) <= set(parts.values())
    assert set(gate.BOOK_SPLITS) <= gate.REVIEWS.keys()
    shared = {}
    for key, review in gate.REVIEWS.items():
        replay = review.replay
        if isinstance(replay, gate.BatchReplay):
            shared.setdefault(replay.script, set()).add(parts[key])
        elif getattr(replay, "func", None) is gate.replay_base:
            shared.setdefault("base", set()).add(parts[key])
    assert shared and all(len(found) == 1 for found in shared.values())
    order = list(gate.REVIEWS)
    first = order.index(gate.BOOK_SPLITS[0])
    assert all(parts[key] == "book" for key in order[:first]
               if parts[key].startswith("book") and gate.shared_anchor(key) == key)
    reviews = dict(gate.REVIEWS)
    del reviews[gate.BOOK_SPLITS[1]]
    original = gate.REVIEWS
    try:
        gate.REVIEWS = reviews
        with pytest.raises(ValueError, match="a book split point is not registered"):
            gate.check(gate.ROOT, reviews, "replay", "book-2")
    finally:
        gate.REVIEWS = original


def test_reservoir_job_keeps_the_shared_proof_replay_together():
    group = tuple(key for key, review in gate.REVIEWS.items()
                  if isinstance(review.replay, gate.BatchReplay)
                  and review.replay.script == "research/frame/check_read.py")
    assert group == gate.RESERVOIR_JOB
    assert len(group) == 9
    assert "ECHO-FIVE" in group
    for missing in group:
        reviews = dict(gate.REVIEWS)
        del reviews[missing]
        with pytest.raises(ValueError, match="incomplete reservoir registration"):
            gate.check(gate.ROOT, reviews, "replay", "reservoir")


def test_registered_observations_replay_offline():
    from research.pointer import replay_observations as observed
    assert set(observed.replay()) == set(gate.OBSERVATION_ROWS)


def test_revised_pointer_needs_both_independently_registered_samples():
    items = gate.inventory(gate.ROOT)
    for key, dependency in (("L-71c", "PRICE"), ("L-71c", "RELIANCE"), ("PRICE", "RELIANCE")):
        review = gate.REVIEWS[key]
        trimmed = replace(review, requires=tuple(k for k in review.requires if k != dependency))
        with pytest.raises(ValueError, match="need both the chain|missing research dependency"):
            gate.validate(gate.ROOT, items, {key: trimmed})


def test_inclusion_rejects_different_sibling():
    import json
    from research.pointer import replay_observations as observed
    saved = json.loads((observed.DATA / "ct.json").read_text())
    path = saved["proof"]["audit_path"]
    path[0], path[1] = path[1], path[0]
    with pytest.raises(ValueError, match="invalid inclusion proof"):
        observed.inclusion(saved)


def test_missing_trace_cannot_count_as_a_failed_write():
    from research.pointer import replay_observations as observed
    records = [dict(id="A", height=0, index=0, verdict="fail", value="1")]
    blocks = [dict(height=0, transactions=2, candidates=[[1, "tx", ["A"]]])]
    with pytest.raises(ValueError, match="missing or mismatched decision"):
        observed.follow(records, blocks, iter(()), 0)


def test_camera_handoffs_and_changed_picture(monkeypatch):
    from research.renderer import check_rail as rail
    evidence = gate.REVIEWS["CAMERA"]
    assert set(evidence.requires) == {"L-63f", "L-117j"}
    assert {"monograph/camera_rail.tex", "research/renderer/Rail.v"} <= evidence.files.keys()
    for name in (gate.BOOK, gate.SPEC):
        assert (gate.ROOT / name).read_text().count(r"\input{camera_rail.tex}") == 1
    rail.scenes()
    rail.recorder()
    render = rail.h.render

    def crop(scene, x):
        return render(scene, min(x, 1))

    monkeypatch.setattr(rail.h, "render", crop)
    with pytest.raises(ValueError, match="pixel mismatch at 2"):
        rail.scenes()


def test_work_filter_separates_computer_research_from_external_dependencies():
    from scripts import open_reviews as view
    items = gate.inventory(gate.ROOT)
    groups = [key for keys in view.WORK.values() for key in keys]
    assert len(groups) == len(set(groups))
    assert set(groups) <= items.keys()
    assert all(view.work_needed(k, item) != "Needs assessment"
               for k, item in items.items() if k not in gate.REVIEWS)
    for key, work in [
        ("TREE-GENERAL", "Open mathematics"), ("POLICIES", "Computer experiment"),
        ("L-3a", "Primary sources"), ("L-T24", "Proof and document checks"), ("PRICE", "Outside records"),
        ("MONITOR", "Outside records"), ("BATH", "Physical tests"),
        ("L-114", "Physical tests"), ("ADVANCE", "Independent verification"),
        ("RESERVOIR-READ", "Independent verification"), ("BUILD", "Publication checks"),
    ]:
        assert view.work_needed(key, items[key]) == work


def test_borrowed_wire_checks_cover_both_lists_and_the_loan(monkeypatch):
    from research.borrowed_room import check_wires as w
    evidence = gate.REVIEWS["WIRES"]
    assert "research/borrowed_room/Wires.v" in evidence.files
    assert "monograph/occupied_wire.tex" in evidence.files
    for source in (gate.WORKINGS, gate.SPEC):
        assert (gate.ROOT / source).read_text().count(r"\input{occupied_wire.tex}") == 1
    assert [(name, len(gates), loan) for name, gates, _, loan in w.lists()] == [
        ("balanced", 56, False), ("regrouped", 54, False), ("loaned", 56, True)]
    with pytest.raises(ValueError, match="illegal Toffoli"):
        w.proof("example", [(1, 2, 1)], 1, False)
    # Reversing the four central gates computes the same change but no
    # longer matches the printed directions gate by gate.
    label, gates, count = next(w.printed())
    gates[29:33] = gates[29:33][::-1]
    assert w.and_tree.verify(range(16), 16, range(17,21), [], gates) == (56, 0, 131072)
    monkeypatch.setattr(w, "printed", lambda: [(label, gates, count)])
    with pytest.raises(ValueError, match="differs from printed"):
        list(w.lists())


def test_reset_bound_needs_complete_reset_and_second_law():
    from research.frame import check_scope_reviews as scope
    items = gate.inventory(gate.ROOT)
    book = (gate.ROOT / gate.BOOK).read_text()
    with pytest.raises(ValueError, match="visible versus physical"):
        scope.reset_premise(items, book.replace("same complete reset state", "same display"))
    key = scope.SPEC + "device-identity"
    items[key] = replace(items[key], scope=items[key].scope.replace(r"\sigma(p)\ge0", ""))
    with pytest.raises(ValueError, match="second law"):
        scope.reset_premise(items, book)


def test_same_receipt_count_can_hide_conflicting_commitments():
    from research.policies import analyze
    groups = analyze.scores(analyze.HERE / "trials.jsonl")
    assert len(groups) == 18
    for name, conflicts, spent in (("fee", 213, 1152), ("bond", 213, 426), ("barrier", 0, 0)):
        rows = groups[32, 96, name]
        assert [r["n"] for r in rows] == [96] * 12
        assert sum(r["bad"] for r in rows) == conflicts
        assert sum(r["spent"] for r in rows) == spent
    analyze.replay()


@pytest.mark.parametrize("change,error", [
    ("reopened", "durable receipts"),
    ("contradictions", "conflicting pages"),
    ("balance", "credit conservation"),
    ("policy", "trial order"),
    ("actions", "admission"),
])
def test_policy_replay_rejects_changed_observation(change, error):
    import json
    from research.policies import analyze
    with (analyze.HERE / "trials.jsonl").open() as log:
        next(log)
        trial = json.loads(next(log))
    if change == "actions":
        trial["actions"][0][3] = False
    elif change == "policy":
        trial["policy"] = "bond"
    else:
        trial[change].append(99)
    with pytest.raises(ValueError, match=error):
        analyze.verify(trial, 0, 0, 96, "fee")


def test_primary_sources_replay_and_reject_wrong_scan():
    from research.frame import check_refunds, check_turing_source
    check_refunds.check(False)
    check_turing_source.replay()
    with pytest.raises(ValueError, match="changed scan"):
        check_turing_source.scan(b"not the printed paper")


@pytest.mark.parametrize("key,expected", [
    (gate.SPEC_MEMORY, "missing matrix and clock"),
    (gate.SPEC_SERVICE, "missing service schedule"),
])
def test_printed_memory_requires_each_proof(key, expected):
    items = gate.inventory(gate.ROOT)
    review = gate.REVIEWS[key]
    for dependency in review.requires:
        missing = tuple(k for k in review.requires if k != dependency)
        with pytest.raises(ValueError, match=expected):
            gate.validate(gate.ROOT, items, {
                **gate.REVIEWS, key: replace(review, requires=missing),
            })
    source = gate.ROOT / "monograph/checks/ch21_dephasing_after_the_tick.v"
    assert source.relative_to(gate.ROOT).as_posix() in review.files
    assert set(re.findall(r"^Print Assumptions PrintedMemory\.(\w+)\.$",
                          source.read_text(), re.M)) == {"decoded", "close_layer", "pair", "service"}


def test_free_walk_reviews_require_construction_and_converse():
    from research.frame import check_strips
    prefix = "X:thiele_machine_math_spec:spec:"
    play, normal = (prefix + label for label in ("mix-play", "mix-normal"))
    assert check_strips.SOURCES["FreeWalk.v"] == "research/frame/FreeWalk.v"
    for key, names in [
        (play, "carry_query free_predecessor reach_tight descend_tight spare"),
        (normal, "normal blank stable ceiling attain two_components"),
    ]:
        assert check_strips.names("FreeWalk", names) <= check_strips.CLAIMS[key]
        assert "research/frame/FreeWalk.v" in gate.REVIEWS[key].files
    assert {play, prefix + "mix-whole", prefix + "mix-free"} <= set(gate.REVIEWS[normal].requires)
    assert prefix + "mix-read" in gate.REVIEWS[play].requires


def test_named_registers_preserve_the_actual_rows_and_meter():
    from research.frame import check_strips
    prefix = "X:thiele_machine_math_spec:spec:"
    key = prefix + "mixing-book"
    assert check_strips.SOURCES["NamedRows.v"] == "research/frame/NamedRows.v"
    required = "prepare normalize executable distinct pennies ceiling project retained meter"
    assert check_strips.names("NamedRows", required) <= check_strips.CLAIMS[key]
    assert "research/frame/NamedRows.v" in gate.REVIEWS[key].files
    assert prefix + "mixing-wall" in gate.REVIEWS[key].requires
    assert "FreeWalk.frozen_reading" in check_strips.CLAIMS[prefix + "mix-normal"]


def test_mixed_wall_review_needs_the_proof_and_all_five_layers():
    from research.frame import check_strips as batch
    prefix = "X:thiele_machine_math_spec:spec:"
    key = prefix + "mixing-exact-scope"
    review = gate.REVIEWS[key]
    assert {prefix + k for k in batch.MIX_PARTS} <= set(review.requires)
    assert batch.MIX_SEARCH in review.files
    assert {"FreeWalk.one_mark", "ch22_mixexact.play_inv",
            "ch22_mixexact.cut_keeps_frozen", "ch22_mixexact.prun_run",
            "ch22_mixexact.the_marks_an_answer_costs_in_the_game"} <= batch.CLAIMS[key]
    with pytest.raises(ValueError, match="Missing complete"):
        batch.check_boards("failures: 0\n")
    with pytest.raises(ValueError, match="layer at 0"):
        batch.check_boards("S=3 n=18: 279482 boards in 6444 classes\n" + "absent\n" * 8)


@pytest.mark.parametrize("key", ["L-91s", "L-91t"])
def test_echo_rates_require_the_actual_physical_trial(key):
    from research.frame import check_read

    proof = gate.REVIEWS[key]
    assert proof.requires == ("L-91q",)
    assert key in gate.RESEARCH_DEPENDENCIES["RESERVOIR-READ"]
    assert {"AgeHistory", "CollectiveDiagonal", "CollectiveStation", "CollectivePaths",
            "CollectiveTrial"} <= set(check_read.MODULES)
    assert "rates" in check_read.COLLECTIVE["CollectiveTrial"]
    assert {f"research/frame/{m}.lean" for m in check_read.MODULES} <= proof.files.keys()
    assert {"monograph/collective_rate.tex", "research/frame/collective_rate.md",
            "tests/test_collective_rate.py"} <= proof.files.keys()
    with pytest.raises(ValueError, match=f"{key}: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_read.py": {"L-91q", "L-91r"}})


def test_desk_reserve_comparison_is_part_of_the_replay():
    for key in ("L-92i", "X:thiele_machine_math_spec:spec:desk-reserve"):
        assert {"research/frame/TwoSettings.lean", "research/frame/growth/stationary.py",
                "research/frame/growth/stationary.md", "research/frame/growth/stationary.json",
                "research/frame/record_sources/verify.py", "tests/test_stationary.py"
                } <= gate.REVIEWS[key].files.keys()


def test_strict_threshold_requires_its_own_replay():
    key = "X:thiele_machine_math_spec:spec:desk-threshold"
    proof = gate.REVIEWS[key]
    assert proof.requires == ("X:thiele_machine_math_spec:spec:desk-rate",)
    assert {"monograph/desk_threshold.tex", "research/frame/DeskThreshold.lean",
            "research/frame/growth/threshold.py", "tests/test_desk_threshold.py"} <= proof.files.keys()
    with pytest.raises(ValueError, match="desk-threshold: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_desk_limits.py": {"L-92h"}})


def test_spectral_base_is_distinct_from_the_degree_review():
    key = "X:thiele_machine_math_spec:spec:desk-spectrum"
    proof = gate.REVIEWS[key]
    previous = "X:thiele_machine_math_spec:spec:desk-threshold"
    assert proof.requires == (previous,)
    assert {"monograph/desk_spectrum.tex", "research/frame/DeskPolicy.lean",
            "research/frame/DeskSpectrum.lean"} <= proof.files.keys()
    with pytest.raises(ValueError, match="desk-spectrum: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_desk_limits.py": {previous}})


def test_rounded_degree_requires_critical_and_positive_rate_proofs():
    key = "X:thiele_machine_math_spec:spec:desk-degree"
    proof = gate.REVIEWS[key]
    previous = "X:thiele_machine_math_spec:spec:desk-spectrum"
    assert proof.requires == (previous,)
    modules = ("DeskDiscount", "DeskRational", "DeskClip", "DeskColumns", "DeskRound",
               "DeskCritical", "Degree", "DeskProfile", "DeskWave", "DeskGrowth")
    assert {f"research/frame/{name}.lean" for name in modules} <= proof.files.keys()
    assert "monograph/desk_degree.tex" in proof.files
    with pytest.raises(ValueError, match="desk-degree: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_desk_limits.py": {previous}})


def test_pole_rule_uses_the_same_degree_as_the_rounded_bound():
    key = "X:thiele_machine_math_spec:spec:desk-pole"
    previous = "X:thiele_machine_math_spec:spec:desk-degree"
    proof = gate.REVIEWS[key]
    assert proof.requires == (previous,)
    assert {"monograph/desk_pole.tex", "research/frame/DeskShape.lean",
            "research/frame/DeskResolvent.lean", "research/frame/DeskSeries.lean",
            "research/frame/DeskPole.lean"} <= proof.files.keys()
    with pytest.raises(ValueError, match="desk-pole: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_desk_limits.py": {previous}})


def test_stationary_play_needs_pole_and_its_own_output():
    previous = "X:thiele_machine_math_spec:spec:desk-pole"
    proof = gate.REVIEWS["X:thiele_machine_math_spec:spec:desk-play"]
    assert proof.requires == (previous,)
    assert {"monograph/desk_play.tex", "research/frame/StationaryPlay.lean",
            "tests/test_stationary_play.py"} <= proof.files.keys()
    with pytest.raises(ValueError, match="desk-play: missing"):
        proof.replay(gate.ROOT, {"research/frame/check_desk_limits.py": {previous}})


def test_tour_requires_both_printed_proofs_and_the_wire_replay(tmp_path, monkeypatch):
    proof = gate.REVIEWS["TOUR"]
    assert {"research/frame/TourProgram.v", "research/frame/TourLayout.v",
            "research/uncomputation/algebraic/chains/bit_tour.py",
            "monograph/chain_tour.tex", "tests/test_bit_tour.py"} <= proof.files.keys()
    (tmp_path / gate.WORKINGS).parent.mkdir()
    for name in (gate.WORKINGS, gate.SPEC):
        (tmp_path / name).write_text(r"\input{chain_tour.tex}")
    calls = []
    monkeypatch.setattr(gate, "room_cases", lambda *args: calls.append(args))
    assert gate.replay_tour(tmp_path) == "TOUR"
    assert calls == [(tmp_path, "tests/test_bit_tour.py")]
    for name in (gate.WORKINGS, gate.SPEC):
        (tmp_path / name).write_text("")
        with pytest.raises(ValueError, match="missing tour proof"):
            gate.replay_tour(tmp_path)
        (tmp_path / name).write_text(r"\input{chain_tour.tex}")


def test_census_rejects_a_missing_board_class(monkeypatch):
    review = gate.REVIEWS[gate.CENSUS]
    assert {"T26-FULL", "L-T26", "X:thiele_machine_math_spec:spec:last-penny"} <= set(review.requires)
    folder = "research/uncomputation/tree_marks/"
    assert {folder + "census." + suffix for suffix in ("cpp", "txt", "md")} <= review.files.keys()
    rows = (gate.ROOT / folder / "census.txt").read_bytes().splitlines(keepends=True)
    rows[-1] = rows[-1].replace(b"138939147", b"138939146")

    assert folder + "Census.v" in review.files
    calls = []

    def damaged(cmd, *, cwd, check, stdout=None, text=False):
        assert check
        calls.append(cmd[0])
        if cmd[0] == "coqc":
            count = 4 if cmd[-1] == "Census.v" else 1
            return gate.subprocess.CompletedProcess(cmd, 0, "Closed under the global context\n" * count)
        return gate.subprocess.CompletedProcess(cmd, 0, b"".join(rows))
    monkeypatch.setattr(gate.subprocess, "run", damaged)
    with pytest.raises(ValueError, match="changed one-mark census"):
        review.replay(gate.ROOT)
    assert calls[:4] == ["coqc", "coqc", "coqchk", "g++"]


def test_binary_chain_rejects_missing_edition_and_incomplete_assumptions(tmp_path, monkeypatch):
    proof = gate.REVIEWS["BINARY-CHAIN"]
    assert {"monograph/binary_chain.tex", "research/uncomputation/algebraic/chains/BinaryChain.lean",
            "research/uncomputation/algebraic/chains/blocks.py", "tests/test_chain_blocks.py"} <= proof.files.keys()
    assert "BINARY-CHAIN" in gate.RESEARCH_DEPENDENCIES["ALG-CHAIN"]
    (tmp_path / gate.WORKINGS).parent.mkdir()
    for name in (gate.WORKINGS, gate.SPEC):
        (tmp_path / name).write_text("")
    for name in (gate.WORKINGS, gate.SPEC):
        with pytest.raises(ValueError, match="missing binary chain"):
            proof.replay(tmp_path)
        (tmp_path / name).write_text(r"\input{binary_chain.tex}")

    def incomplete(*args, **kwargs):
        return gate.subprocess.CompletedProcess(args, 0, "'BinaryChain.subexp' depends on axioms: [sorryAx]\n")
    monkeypatch.setattr(gate.subprocess, "run", incomplete)
    with pytest.raises(ValueError, match="Unexpected binary chain proof reports"):
        proof.replay(tmp_path)


def test_tree_calls_rejects_missing_edition_and_incomplete_assumptions(tmp_path, monkeypatch):
    proof = gate.REVIEWS["TREE-CALLS"]
    assert {"research/uncomputation/algebraic/ThreeReads.cpp",
            "research/uncomputation/algebraic/three_reads.md",
            "research/uncomputation/algebraic/three_reads.py",
            "tests/test_three_reads.py"} <= proof.files.keys()
    assert {"monograph/tree_calls.tex", "research/uncomputation/algebraic/Calls.lean",
            "research/uncomputation/algebraic/regprog.py", "tests/test_tree_calls.py"} <= proof.files.keys()
    (tmp_path / gate.WORKINGS).parent.mkdir()
    for name in (gate.WORKINGS, gate.SPEC):
        (tmp_path / name).write_text("")
    for name in (gate.WORKINGS, gate.SPEC):
        with pytest.raises(ValueError, match="missing whole-call proof"):
            proof.replay(tmp_path)
        (tmp_path / name).write_text(r"\input{tree_calls.tex}")

    def incomplete(*args, **kwargs):
        return gate.subprocess.CompletedProcess(args, 0, "'Calls.fork' depends on axioms: [sorryAx]\n")
    monkeypatch.setattr(gate.subprocess, "run", incomplete)
    with pytest.raises(ValueError, match="Unexpected call proof reports"):
        proof.replay(tmp_path)


@pytest.mark.parametrize("key", ["L-T35", "X:thiele_machine_math_spec:spec:tree-floors"])
def test_more_room_at_133_remains_a_required_check(key):
    items = gate.inventory(gate.ROOT)
    assert "split through 133" in items["T35-ROOM"].scope
    assert "TREE-ACROSS" in gate.RESEARCH_DEPENDENCIES["T35-ROOM"]
    assert "L-T21" in gate.REVIEWS["TREE-ACROSS"].requires
    attempt = replace(gate.REVIEWS["TREE-ACROSS"],
                      scope_digest=gate.digest(items[key].scope), requires=())
    with pytest.raises(ValueError, match="original split through 133"):
        gate.validate(gate.ROOT, items, {key: attempt})


def test_paper_thresholds_need_both_large_rows_and_numbered_plays(monkeypatch):
    key = gate.PAPER_THRESHOLDS
    review = gate.REVIEWS[key]
    assert gate.replay_partition(key) == "tree-thresholds"
    assert "TREE-PLAN" in review.requires
    assert gate.REVIEWS["TREE-PLAN"].files.items() <= review.files.items()
    folder = "research/uncomputation/tree_clock_tools/checked/"
    assert {folder + name for name in ("Fast8.v", "Fast9.v", "Printed.v", "NoSlack.v",
                                       "Least.v", "Converse.v")} <= review.files.keys()
    proof = (gate.ROOT / folder / "Printed.v").read_text().split("Proof.")[0]
    rows = re.findall(r"threshold (\d+) (\d+) (\d+)", proof)
    paper = (gate.ROOT / "research/papers/room_time_erasure.tex").read_text()
    table = paper.split(r"\label{thm:thresholds}")[1].split(r"\end{array}")[0]
    cols = [list(map(int, re.findall(r"&(\d+)", line)))
            for line in table.splitlines() if "&" in line]
    assert len(rows) == 9
    assert [(int(i) + 1, int(v), int(c)) for i, v, c in rows] == list(zip(*cols, strict=True))
    calls = []

    def capture(cmd, *, check, cwd):
        assert check and cwd == gate.ROOT
        calls.append(cmd)
    monkeypatch.setattr(gate.subprocess, "run", capture)
    assert review.replay(gate.ROOT) == key
    build, examples = calls
    assert build[1:] == [str(gate.ROOT / folder / "check_corners.py"), "--printed"]
    assert "tests/test_threshold_reports.py" in examples
    assert "tests/test_paper_tables.py::test_tree_and_mark_tables" in examples


def test_every_mark_budget_and_both_objectives_are_required():
    review = gate.REVIEWS["MARK-CLOCK"]
    assert gate.replay_partition("MARK-CLOCK") == "tree-marks"
    assert gate.CENSUS in review.requires
    assert sum(key.startswith(gate.MARKS + "out4/") for key in review.files) == 46
    assert sum(key.startswith(gate.MARKS + "outM/") for key in review.files) == 232
    for path in ["ShortFoot.v", "JoinVisit.v", "Visit10.v", "turns.md", "Frontier.v", "orbits.hpp", "raw.sha256", "check_clocks.py"]:
        assert gate.MARKS + path in review.files
    assert "research/uncomputation/tree_clock_tools/checked/Weave.v" in review.files
    assert "tests/test_mark_turns.py" in review.files
    assert gate.MARKS + "orbits.hpp" in gate.REVIEWS[gate.CENSUS].files
    for task in ["MARK-DATA", "MARK-BLOCK"]:
        assert "MARK-CLOCK" in gate.RESEARCH_DEPENDENCIES[task]


def test_general_gaps_need_the_clocks_and_the_board_proof():
    review = gate.REVIEWS["MARK-DATA"]
    assert review.requires == ("MARK-CLOCK",)
    assert review.replay is gate.replay_mark_data
    for file in ["Once.v", "Gap.v", "Zones.v", "ZoneCheck.v", "Splice.v", "Frontier.v",
                 "zone_cases.py", "psi.py", "h5_large_S_certified.txt"]:
        assert gate.MARKS + file in review.files
    assert set(gate.marked_tables()) <= set(review.files)


def test_clean_growth_leaves_both_marginal_questions_live():
    review = gate.REVIEWS["MARK-GROWTH"]
    assert review.requires == ("MARK-DATA",)
    assert "MARK-GROWTH" in gate.RESEARCH_DEPENDENCIES["MARK-SPEED"]
    for file in ["Gap.v", "Zones.v", "Splice.v", "Speed.v", "Earlier.v", "fastest.py",
                 "CutPrice.v", "cut_price.py", "cut_price.md"]:
        assert gate.MARKS + file in review.files
    assert "marginal saving per additional mark for reach and clean" in gate.inventory(gate.ROOT)["MARK-SPEED"].scope


def test_chain_comparisons_require_all_endpoints_and_the_actual_gate_checks(tmp_path, monkeypatch):
    required = {"BINARY-CHAIN", "TWO-READS", "L-T14", "L-T18", "TOUR"}
    review = gate.REVIEWS["ALG-CHAIN"]
    assert required <= set(review.requires)
    assert required <= gate.RESEARCH_DEPENDENCIES["ALG-CHAIN"]
    assert "monograph/chain_reads.tex" in gate.REVIEWS["TWO-READS"].files
    (tmp_path / gate.WORKINGS).parent.mkdir()
    for edition in (gate.WORKINGS, gate.SPEC):
        (tmp_path / edition).write_text("")
    for edition in (gate.WORKINGS, gate.SPEC):
        with pytest.raises(ValueError, match="missing two readings"):
            gate.replay_two_reads(tmp_path)
        (tmp_path / edition).write_text(r"\input{chain_reads.tex}")
    monkeypatch.setattr(gate.subprocess, "check_output", lambda *a, **kw: "[sorryAx]\n")
    with pytest.raises(ValueError, match="two-read proof"):
        gate.replay_two_reads(tmp_path)
    with pytest.raises(ValueError, match="word proof"):
        review.replay(tmp_path)


@pytest.mark.parametrize("edition", [gate.WORKINGS, gate.SPEC])
@pytest.mark.parametrize("copies", [0, 2])
def test_timed_visit_needs_one_proof_in_each_edition(tmp_path, edition, copies):
    (tmp_path / "monograph").mkdir()
    for path in (gate.WORKINGS, gate.SPEC):
        (tmp_path / path).write_text("\\input{tree_handoff.tex}\n" * (copies if path == edition else 1))
    with pytest.raises(ValueError, match="missing timed visit proof"):
        gate.REVIEWS["TREE-PREFIX"].replay(tmp_path)


@pytest.mark.parametrize("label", ["wide-room", "tree-poly"])
def test_visit_conversion_cannot_certify_unrestricted_minima(label):
    key = "X:thiele_machine_math_spec:spec:" + label
    items = gate.inventory(gate.ROOT)
    visit = gate.REVIEWS["TREE-PREFIX"]
    attempt = replace(visit, scope_digest=gate.digest(items[key].scope),
                      requires=("TREE-PREFIX",))
    with pytest.raises(ValueError, match="distinct supporting evidence"):
        gate.validate(gate.ROOT, items, {"TREE-PREFIX": visit, key: attempt})


@pytest.mark.parametrize("key", ["MARK-SPLIT", "MARK-WIDE"])
def test_marked_clocks_cover_both_editions_and_board_replay(key):
    from research.uncomputation.tree_marks.three import SMALL, schedule

    split = gate.REVIEWS["MARK-SPLIT"]
    wide = gate.REVIEWS["MARK-WIDE"]
    assert "MARK-SPLIT" in wide.requires and "MARK-GROWTH" in split.requires
    for main in ["MARK-BLOCK", "MARK-SPEED"]:
        assert "MARK-WIDE" in gate.RESEARCH_DEPENDENCIES[main]
    for proof, review in [("Greedy", split), ("Three", wide)]:
        assert gate.MARKS + proof + ".v" in review.files
        assert gate.MARKS + proof.lower() + ".py" in review.files
    if key == "MARK-WIDE":
        text = (gate.ROOT / "monograph/mark_savings.tex").read_text()
        short = text.split("Toggle these sites")[1].split(r"\end{quote}")[0]
        for name, h in [("Two", 2), ("Three", 3), ("Four", 4)]:
            row = short.split(name + ".")[1].split(".")[0]
            assert list(map(int, re.findall(r"\d+", row))) == SMALL[h]
        lengths = [len(schedule(6, 33, i)) for i in range(5)]
        assert lengths == [441, 377, 317, 257, 253]
        assert "441, 377, 317, 257 and 253" in text
        assert gate.MARKS + "Edge.v" in wide.files
        assert [len(schedule(5, 16, e)) for e in range(6)] == [219, 189, 161, 133, 127, 125]
        assert "Take away one more penny" in text
    else:
        assert "tests/test_greedy_cuts.py" in split.files
        assert "tests/test_mark_savings.py" in wide.files


def test_algebraic_tree_needs_the_growth_proof_and_all_comparisons(tmp_path, monkeypatch):
    proof = gate.REVIEWS["ALG-TREE"]
    assert {"TREE-CALLS", "MARK-DATA"} <= set(proof.requires)
    assert set(proof.requires) <= gate.RESEARCH_DEPENDENCIES["ALG-TREE"]
    assert len([p for p in proof.files if "/out/play_" in p]) == 18
    for file in ("Four.lean", "Carry.lean", "carry.py", "results.csv", "results_hybrid.csv"):
        assert "research/uncomputation/algebraic/" + file in proof.files
    (tmp_path / gate.WORKINGS).parent.mkdir()
    for edition in (gate.WORKINGS, gate.SPEC):
        (tmp_path / edition).write_text(r"\input{tree_calls.tex}")

    def truncated(*args, **kwargs):
        return "".join(f"'Carry.{name}' depends on axioms: [propext, Quot.sound]\n"
                       for name in ("correct", "count", "recurrence", "beats"))
    monkeypatch.setattr(gate.subprocess, "check_output", truncated)
    with pytest.raises(ValueError, match="unexpected Carry"):
        proof.replay(tmp_path)


def test_common_board_reduction_needs_every_earlier_clock():
    key = "TREE-MEETING"
    assert gate.replay_partition(key) == "tree-meeting"
    assert key in gate.RESEARCH_DEPENDENCIES["T35-ROOM"]
    review = gate.REVIEWS[key]
    items = gate.inventory(gate.ROOT)
    for name in ("TREE-PHOTO", "TREE-NINE", "TREE-TEN", "TREE-ELEVEN", "TREE-ACROSS"):
        trimmed = replace(review, requires=tuple(k for k in review.requires if k != name))
        with pytest.raises(ValueError, match="missing research dependency"):
            gate.validate(gate.ROOT, items, {key: trimmed})


def test_all_heights_and_clean_terms_have_separate_evidence():
    items = gate.inventory(gate.ROOT)
    for key, names in [
        ("TREE-REACH", ("Savings.v", "Divide.v", "Ladder.v")),
        ("T35-ROOM", ("Formula.v", "formula_rows.py")),
    ]:
        review = gate.REVIEWS[key]
        for name in names:
            assert "research/uncomputation/tree_clock_tools/checked/" + name in review.files
        for dependency in gate.RESEARCH_DEPENDENCIES[key]:
            trimmed = replace(review, requires=tuple(k for k in review.requires if k != dependency))
            with pytest.raises(ValueError, match="missing research dependency"):
                gate.validate(gate.ROOT, items, {key: trimmed})
    # A successful run for the old stock alone cannot certify either extension.
    for key in ("TREE-REACH", "T35-ROOM"):
        replay = gate.REVIEWS[key].replay
        with pytest.raises(ValueError):
            replay(gate.ROOT, {replay.script: {"TREE-ACROSS"}})


def test_credits_require_recurrence_and_diagonal(monkeypatch):
    proof = gate.REVIEWS[gate.CREDITS]
    assert set(proof.requires) == {gate.SETTLES, gate.LATE,
                                  "X:thiele_machine_math_spec:spec:zermelo",
                                  "X:thiele_machine_math_spec:spec:diagonal"}
    assert "research/frame/Recurrence.lean" in proof.files
    monkeypatch.setattr(gate.subprocess, "run", lambda *args, **kwargs: None)
    monkeypatch.setattr(gate.subprocess, "check_output", lambda *args, **kwargs: "")
    with pytest.raises(ValueError, match="Unexpected recurrence"):
        proof.replay(gate.ROOT)


def test_fixed_ladder_keeps_equality_open():
    review = gate.REVIEWS["L-63c"]
    assert review.requires == (gate.BOUNDED_LADDER,)
    assert "research/frame/Hierarchy.lean" in gate.REVIEWS[gate.BOUNDED_LADDER].files
    assert "cited; open" in gate.inventory(gate.ROOT)["L-63c"].scope
    with pytest.raises(ValueError, match="bounded-ladder: missing"):
        gate.REVIEWS[gate.BOUNDED_LADDER].replay(gate.ROOT, {gate.LADDER_CHECK: {"L-63c"}})


def test_revision_budgets_distinguish_fixed_and_computable_bounds(monkeypatch):
    from research.frame.record_sources import revisions
    from scripts import check_closure as gate

    revisions.sources()
    changes = revisions.SOURCES["changes"][-1]
    monkeypatch.setitem(changes, 481, "constant allowance")
    with pytest.raises(ValueError, match="Source evidence differs for changes"):
        revisions.sources()
    check = gate.REVIEWS["L-63b"]
    assert "research/frame/Revisions.lean" in check.files
    with pytest.raises(ValueError, match="L-63b: missing"):
        check.replay(gate.ROOT, {check.replay.script: {"L-63c"}})


def test_cache_version_evidence_is_release_specific(monkeypatch):
    from research.frame.record_sources import cache

    cache.sources()
    cache.boundaries()
    monkeypatch.setitem(cache.SOURCES["type"][-1], 911, "type_cache_clear(cache, 1)")
    with pytest.raises(ValueError, match="Source evidence differs for type"):
        cache.sources()
    assert gate.REVIEWS["L-56b"].requires == ("L-55", "L-56", "L-57")


def test_escape_rate_is_a_conditional_model_result(monkeypatch):
    from research.frame.record_sources import escape

    escape.sources()
    assert "research/frame/Escape.lean" in gate.REVIEWS["L-103"].files
    monkeypatch.setitem(escape.SOURCES["integral"][-1], 1639, "zero temperature")
    with pytest.raises(ValueError, match="Source evidence differs for integral"):
        escape.sources()


def test_history_comparison_requires_motion_and_label(monkeypatch):
    from research.frame.record_sources import outcome

    outcome.sources()
    outcome.example()
    assert gate.REVIEWS["L-85"].requires == ("L-84b", gate.OUTCOME_LABEL)
    assert "research/frame/Outcome.lean" in gate.REVIEWS[gate.OUTCOME_LABEL].files
    with pytest.raises(ValueError, match="L-85: missing"):
        gate.REVIEWS["L-85"].replay(gate.ROOT, {gate.OUTCOME_CHECK: {gate.OUTCOME_LABEL}})
    monkeypatch.setitem(outcome.SOURCES["weight"][-1], 175, "hard cutoff")
    with pytest.raises(ValueError, match="Recheck weight"):
        outcome.sources()


def test_outcome_fails_if_original_lean_reports_are_lost(monkeypatch):
    from research.frame.record_sources import outcome

    monkeypatch.setattr(outcome, "check_output", lambda *a, **kw: "Outcome.hidden")
    with pytest.raises(ValueError, match="Unexpected outcome assumptions"):
        outcome.proof()


def test_cooling_does_not_settle_the_experiments(monkeypatch):
    from research.frame import check_cooling as cooling

    replay = gate.REVIEWS[cooling.KEY]
    assert "research/frame/Cooling.lean" in replay.files
    assert replay.requires == (gate.OUTCOME_LABEL,)
    cooling.drift()
    cooling.tight(11)
    monkeypatch.setattr(cooling, "check_output", lambda *a, **kw: "Cooling.normal")
    with pytest.raises(ValueError, match="Unexpected cooling assumptions"):
        cooling.proof()


@pytest.mark.parametrize("key", [gate.TREE_SPACE, gate.TREE_TIME])
def test_tree_stocks_need_citation_and_independent_checks(key):
    assert gate.REVIEWS[key].replay == gate.BatchReplay(gate.STOCK_REPLAY, key)
    items = gate.inventory(gate.ROOT)
    current = gate.REVIEWS[key]
    for name in ("research/frame/tree_stocks.md", "research/frame/TreeStocks.v",
                 "research/frame/check_tree_stocks.py", "research/frame/EarlierTree.v"):
        files = dict(current.files)
        del files[name]
        with pytest.raises(ValueError, match="stock comparison|distinct supporting evidence"):
            gate.validate(gate.ROOT, items, {**gate.REVIEWS, key: replace(current, files=files)})
    dependency = "L-T21" if key == gate.TREE_SPACE else gate.TREE_SPACE
    short = replace(current, requires=tuple(d for d in current.requires if d != dependency))
    with pytest.raises(ValueError, match="missing tree floor or clock"):
        gate.validate(gate.ROOT, items, {**gate.REVIEWS, key: short})


def test_tree_source_rejects_a_substituted_edition():
    from research.frame.check_tree_stocks import scan, SOURCES
    for _, _, _, digest, anchors in SOURCES:
        with pytest.raises(ValueError, match="Wrong edition"):
            scan(b"unverified page", digest, anchors)


def test_split_one_mark_replays_in_both_editions_and_leaves_exact_question_open(tmp_path, monkeypatch):
    review = gate.REVIEWS["MARK-ONE"]
    assert gate.MARKS + "FirstSplit.v" in review.files
    assert "monograph/separate_jobs.tex" in review.files
    assert "tests/test_one_more_mark.py" in review.files
    assert "MARK-SPLIT" in review.requires
    assert "MARK-ONE" in gate.RESEARCH_DEPENDENCIES["MARK-BLOCK"]
    calls = []
    monkeypatch.setattr(gate, "check_mark_proofs", lambda root, args: calls.append(args))
    monkeypatch.setattr(gate, "room_cases", lambda root, name: calls.append(name))
    for edition in (gate.WORKINGS, gate.SPEC):
        target = tmp_path / edition
        target.parent.mkdir(exist_ok=True)
        target.write_text((gate.ROOT / edition).read_text())
    assert review.replay(tmp_path) == "MARK-ONE"
    assert calls == [(("FirstSplit.v", 6),), "tests/test_one_more_mark.py"]
    for edition in (gate.WORKINGS, gate.SPEC):
        target = tmp_path / edition
        text = target.read_text()
        for copies in (0, 2):
            line = r"\input{separate_jobs.tex}"
            target.write_text(text.replace(line, "\n".join([line] * copies)))
            with pytest.raises(ValueError, match="missing split bound"):
                review.replay(tmp_path)
        target.write_text(text)


def test_withdrawn_tasks_keep_their_rows_and_name_a_real_commit():
    items = gate.inventory(gate.ROOT)
    gone = gate.withdrawn(gate.ROOT, items)
    assert set(gone) == {"ROOT-ALARM", "ROOT-MEMORY", "ROOT-RESERVOIR", "ROOT-LINK", "T35-DIST"}
    assert not gone.keys() & gate.REVIEWS.keys()
    for key, (date, commit, reason) in gone.items():
        assert items[key].track == "Proof" and items[key].scope
        subprocess.check_call(["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=gate.ROOT)
        day = subprocess.check_output(["git", "show", "-s", "--format=%cs", commit], cwd=gate.ROOT, text=True).strip()
        assert day <= date, key


@pytest.mark.parametrize("old, new", [
    ("| ROOT-ALARM | 2026-12-18 |", "| L-92d | 2026-12-18 |"),
    ("| ROOT-ALARM | 2026-12-18 |", "| NO-SUCH-ROW | 2026-12-18 |"),
    ("| ROOT-ALARM | 2026-12-18 |", "| ROOT-MEMORY | 2026-12-18 |"),
    ("| ROOT-LINK | 2026-12-18 | ce3c31a |", "| ROOT-LINK | 2026-12-18 | ce3c31a | Too hard. |\n| BREAKTHROUGH | 2026-12-18 | ce3c31a |"),
    ("Risk so far is not a record", "Risk is not a record"),
    ("<!-- withdrawn:start -->", "<!-- withdrawn -->"),
])
def test_a_changed_withdrawal_table_is_refused(tmp_path, old, new):
    index = (gate.ROOT / gate.INDEX).read_text(encoding="utf-8")
    assert old in index
    (tmp_path / gate.INDEX).write_text(index.replace(old, new, 1), encoding="utf-8")
    with pytest.raises(ValueError):
        gate.withdrawn(tmp_path, gate.inventory(gate.ROOT))
