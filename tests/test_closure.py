"""Regression cases for the difference between inventory, evidence and closure."""

from dataclasses import replace
import os
import subprocess

import pytest

from scripts import check_closure as gate
from research.uncomputation.decomposition.settle import chain_table


def test_inventory_covers_every_printed_row():
    items = gate.inventory(gate.ROOT)
    gate.validate(gate.ROOT, items, gate.REVIEWS)
    ledger = {
        "L-" + line.split(r".\enspace ")[0].strip()
        for line in (gate.ROOT / gate.BOOK).read_text().splitlines()
        if r".\enspace " in line and line.endswith(r"\\") and " & " in line
    }
    assert {key for key in items if key.startswith("L-")} == ledger
    assert {"L-T35", "L-91b", "L-117k", "RETURN-44", "RETURN-69"} <= items.keys()


@pytest.mark.parametrize("key", ["L-T35", "TREE-CLEAN"])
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
if [ "$1" = ch22_toll.v ]; then exit 0; fi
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
    for key in ("L-73b", "L-110e", "L-T2"):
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
    revisions = git("rev-list", "--first-parent", "HEAD", "--", gate.INDEX, gate.MAP)
    for rev in revisions.splitlines():
        index = git("show", f"{rev}:{gate.INDEX}")
        if "<!-- obligations:start -->" not in index:
            break  # Editions before the register.
        table = index.split("<!-- obligations:start -->")[1].split("<!-- obligations:end -->")[0]
        prior = {line.split("|")[1].strip() for line in table.splitlines()[3:] if line.startswith("| ")}
        prior.update("L-" + line.split("|")[1].strip()
                     for line in git("show", f"{rev}:{gate.MAP}").splitlines()
                     if line.startswith("| ") and not line.startswith("| #"))
        assert prior <= current.keys(), f"Obligations lost from {rev}: {prior - current.keys()}"
