"""Regression tests for source-level proof-audit rules."""
from __future__ import annotations

import sys
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent


def _inquisitor_module():
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    try:
        import inquisitor  # type: ignore[import-not-found]
    finally:
        sys.path.pop(0)
    return inquisitor


def test_nested_true_conjunct_with_closing_delimiter_is_reported(tmp_path: Path) -> None:
    """The historical vacuity shape must not pass the static scanner."""
    source = tmp_path / "StressEnergyDynamics.v"
    source.write_text(
        """Theorem information_gravity_coupling : forall s m threshold,
  high_stress_energy_module s m threshold ->
  exists encoding_bound,
    (module_encoding_length s m >= encoding_bound)%nat /\\
    (forall (trace : list vm_instruction) (s' : VMState),
      (exists (mid : ModuleID), In (instr_pnew region encoding_bound) trace) ->
      True
    ).
Proof.
  intros s m threshold Hhigh.
  exists (module_encoding_length s m).
  split.
  - apply PeanoNat.Nat.le_refl.
  - intros trace s' Hpnew.
    trivial.
Qed.
""",
        encoding="utf-8",
    )

    inquisitor = _inquisitor_module()
    findings = inquisitor.scan_vacuous_conjunction(source)

    assert any(
        finding.rule_id == "VACUOUS_CONJUNCTION"
        and finding.line == 1
        for finding in findings
    ), [(finding.rule_id, finding.line, finding.snippet) for finding in findings]


def test_phantom_foundation_import_is_not_satisfied_by_binder_names(tmp_path: Path) -> None:
    """A file that imports AxThiele and only uses binders named n, S or H must be
    reported; the declared-name sets hold real identifiers, not binder-like names."""
    inquisitor = _inquisitor_module()
    names = inquisitor._foundation_module_decls("AxThiele")
    for binder in ("n", "S", "H", "a", "i", "_", "mu", "run", "err", "pc"):
        assert binder not in names, binder
    assert "latch_sys" in names and "history_lift" in names

    source = tmp_path / "UsesOnlyBinders.v"
    source.write_text(
        "From Coq Require Import Arith.\n"
        "From Kernel Require Import AxThiele.\n"
        "\n"
        "Theorem plus_zero_right : forall n : nat, n + 0 = n.\n"
        "Proof. intros n. rewrite Nat.add_0_r. reflexivity. Qed.\n",
        encoding="utf-8",
    )
    findings = inquisitor.scan_phantom_imports(source)
    assert [f.rule_id for f in findings] == ["PHANTOM_KERNEL_IMPORT"], findings


def test_foundation_import_that_uses_a_declared_name_is_accepted(tmp_path: Path) -> None:
    inquisitor = _inquisitor_module()
    source = tmp_path / "UsesLatch.v"
    source.write_text(
        "From Kernel Require Import AxThiele.\n"
        "\n"
        "Theorem latch_member : ax_thiele latch_sys (fun b => b = false).\n"
        "Proof. exact latch_is_thiele. Qed.\n",
        encoding="utf-8",
    )
    assert inquisitor.scan_phantom_imports(source) == []


def test_sliced_interface_is_recognized_but_unused_import_is_rejected(tmp_path: Path) -> None:
    inquisitor = _inquisitor_module()
    source = REPO_ROOT / "coq/audit/IntrinsicBoundary.v"
    assert inquisitor._scan_foundation_utilization(REPO_ROOT, [source]) == []
    assert inquisitor.scan_phantom_imports(source) == []

    folder = tmp_path / "coq"
    folder.mkdir()
    unused = folder / "UnusedSlice.v"
    theorem = "Theorem identity_nat : forall n : nat, n = n.\nProof. reflexivity. Qed.\n"
    unused.write_text("From Minimal Require Import SlicedEstablishment.\n" + theorem)
    assert [f.rule_id for f in inquisitor.scan_phantom_imports(unused)] == [
        "PHANTOM_KERNEL_IMPORT"
    ]
    unused.write_text(theorem)
    assert [f.rule_id for f in inquisitor._scan_foundation_utilization(tmp_path, [unused])] == [
        "FOUNDATION_UTILIZATION_GAP"
    ]


def test_kernel_file_importing_an_unknown_namespace_is_a_tier1_finding(tmp_path: Path) -> None:
    """Under coq/kernel/ only Coq, Kernel, Minimal and TestFixtures may be imported;
    any other namespace, in a From line or a qualified Require, is reported unless
    a SCOPE NOTE above it gives the reason."""
    inquisitor = _inquisitor_module()
    kernel = tmp_path / "coq" / "kernel"
    kernel.mkdir(parents=True)

    def scan(name: str, body: str):
        source = kernel / name
        source.write_text(body, encoding="utf-8")
        return [f.rule_id for f in inquisitor.scan_scope_drift(source)]

    allowed = (
        "From Coq Require Import List.\n"
        "From Kernel Require Import Foo.\n"
        "Require Minimal.SliceCore.\n"
        "Require Import Kernel.Bar Minimal.Representation.\n"
    )
    assert scan("Allowed.v", allowed) == []
    assert scan("FromLine.v", "From Mystery Require Import Foo.\n") == ["SCOPE_DRIFT_TIER1"]
    assert scan("QualifiedLine.v", "Require Import Mystery.Foo.\n") == ["SCOPE_DRIFT_TIER1"]
    assert scan(
        "Noted.v",
        "(* SCOPE NOTE: cross-tier import for a pinned external library. *)\n"
        "From Mystery Require Import Foo.\n",
    ) == []


def test_implication_requires_an_unconditional_premise(tmp_path: Path) -> None:
    audit = _inquisitor_module()
    source = tmp_path / "Bounds.v"
    source.write_text(r"""Definition budget b P Q := if b then P else Q.
Definition both P Q := P /\ Q.
Lemma conditional : budget b P Q -> P.
Lemma nested : P -> (Q -> P) /\ Q.
Lemma projected : both P Q -> P.
Lemma repeated : (P <-> Q) -> (P <-> Q).
Definition choice P Q R := P \/ Q /\ R.
Lemma disjunct : choice P Q R -> R.
""")
    assert [f.line for f in audit.scan_tautological_implication(source)] == [5, 6]


def test_length_witness_must_be_the_bound_variable(tmp_path: Path) -> None:
    audit = _inquisitor_module()
    source = tmp_path / "Rows.v"
    source.write_text(r"""Lemma size l : exists n, length l = n.
Proof. exists (length l). reflexivity.
Qed.
Lemma row t q : exists x, length x = t /\ ends x = q.
Proof. exists (make_row t q). split; auto.
Qed.
""")
    assert [f.line for f in audit.scan_trivial_existentials(source)] == [1]


def test_board_invariant_is_independent_of_physics(tmp_path: Path) -> None:
    audit = _inquisitor_module()
    source = tmp_path / "Reading.v"
    source.write_text("Lemma board : valid invariant.\nLemma physical : valid entropy.\n")
    assert [f.line for f in audit.scan_physics_analogy_contract(source)] == [2]
