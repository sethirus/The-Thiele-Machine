"""Kernel checks of the proved slot test on small trees, with wrong bounds.

The full thirteen-place replay is checked/check_slot13.py. Here the same
proved test runs on the height-four and height-five trees, whose clean
bounds slot_bound.cpp prints in a few seconds, and must reject each of
them raised by one."""
from pathlib import Path
import re
import subprocess

import pytest

from research.uncomputation.tree_clock_tools.checked import check_slot13

CHECKED = Path(check_slot13.__file__).resolve().parent
CASE = """From Coq Require Import NArith.
Require Import Fold SlotCertify.
Lemma passes : certify {stock} {width} {bound} (slot_plans {stock} {height}) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem result : bounds {height} {stock} 0 (Some {bound}).
Proof. exact (certify_ok _ _ _ _ passes). Qed.
Print Assumptions result.
"""


def prove(work, name, height, stock, width, bound):
    (work / f"{name}.v").write_text(
        CASE.format(height=height, stock=stock, width=width, bound=bound))
    return subprocess.run(["coqc", "-q", "-noglob", f"{name}.v"], cwd=work,
                          text=True, capture_output=True)


@pytest.mark.coq
@pytest.mark.per_test_timeout(1800)
def test_small_trees_and_raised_bounds(tmp_path):
    check_slot13.framework(tmp_path)
    # (height, places, width, lower) from slot_bound.cpp with --audit.
    # The thirteen-place case uses the same level plans as the main proof.
    for height, stock, width, lower in ((4, 7, 3, 155), (5, 9, 4, 339), (5, 13, 4, 225)):
        name = f"H{height}S{stock}"
        good = prove(tmp_path, name, height, stock, width, lower)
        assert good.returncode == 0, good.stderr
        assert good.stdout.splitlines() == ["Closed under the global context"]
        bad = prove(tmp_path, name + "Up", height, stock, width, lower + 1)
        assert bad.returncode != 0
        assert "Error" in bad.stderr


def test_main_statement_matches_the_search():
    text = (CHECKED / "Slot13.v").read_text()
    # Parameters of `slot_bound 6 13 5 --audit`, and its printed lower bound.
    assert "certify 13 5 667 plans13" in text
    assert "plans13 = slot_plans 13 6" in text
    assert "Theorem slot13 : bounds 6 13 0 (Some 667)." in text
    assert re.search(r"Print Assumptions clean_thirteen\.\s*$", text)
    assert "vm_cast_no_check" in text and "Admitted" not in text
    names = [name for name, _ in check_slot13.FRAMEWORK + check_slot13.FINAL]
    for name in names:
        if name != "ch22_tree_floors":
            source = (CHECKED / f"{name}.v").read_text()
            assert "Axiom" not in source and "Admitted" not in source
