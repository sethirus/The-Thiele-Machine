"""Every sentence of the book and the research notes has a coverage record (COVERAGE)."""
import subprocess
import sys
from pathlib import Path

from scripts import coverage
from research.frame.check_coverage import scan

ROOT = Path(__file__).resolve().parents[1]


def test_every_sentence_has_a_record():
    done = subprocess.run([sys.executable, "-m", "scripts.coverage"], cwd=ROOT, text=True,
                          capture_output=True)
    assert done.returncode == 0, done.stdout[-2000:]
    assert done.stdout.strip().endswith(" 0 problems")


def test_records_are_refused_when_wrong():
    assert coverage.valid("L-does-not-exist", {"L-1"}) is not None
    assert coverage.valid("L-1,story-like", {"L-1"}) is not None
    assert coverage.valid("check:2+2==5", set()) is not None
    assert coverage.valid("check:__import__('os')", set()) is not None
    assert coverage.valid("check:2+2==4", set()) is None
    assert coverage.valid("L-1", {"L-1"}) is None


def test_planted_unproved_steps_are_found():
    assert scan("a.v", "Axiom x : False.")
    assert scan("a.v", "Lemma l : True.\nProof. Admitted.")
    assert scan("a.v", "Lemma l : 1 = 2.\nProof. admit. Qed.")
    assert scan("a.v", "Parameter p : nat.")
    assert scan("a.v", "Variable v : nat.")
    assert scan("a.lean", "theorem t : False := by sorry")
    assert scan("a.lean", "axiom ax : False")


def test_discharged_premises_pass():
    assert not scan("a.v", "Section S.\nVariable v : nat.\nHypothesis h : v = 1.\nEnd S.")
    assert not scan("a.v", "Module Type B.\nParameter p : nat.\nEnd B.")
    assert not scan("a.v", "(* Axiom x : False. *)\nFixpoint admit (n:nat) := n.")
    assert not scan("a.lean", "-- sorry\n/- axiom -/ theorem t : True := trivial")
