(* Which photograph? The automatic tick and optional certificate have
   different histories. Keep their observation functions separate. *)
From Coq Require Import List Bool Arith.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowLift ShadowTuring TuringComplete.
Require Import ch23_what_a_run_computes.
Import ListNotations ProperSubsumption.

Theorem count_recovers_tick (d : TM_Delta) c n :
  snd (ax_run (X:=tick_lift d) (repeat tt n) (c,false)) = negb (Nat.eqb n 0) /\
  ax_total (X:=tick_lift d) (repeat tt n) = n.
Proof.
  rewrite tick_lift_run. split; [reflexivity|].
  induction n; simpl; auto.
Qed.

Definition empty_table : TM_Delta := fun _ _ => None.

Theorem stopped_photographs (c : TM_Config) :
  ax_run (X:=tick_lift empty_table) [] (c,false) = (c,false) /\
  ax_run (X:=tick_lift empty_table) [tt] (c,false) = (c,true) /\
  ax_total (X:=tick_lift empty_table) [] = 0 /\
  ax_total (X:=tick_lift empty_table) [tt] = 1.
Proof. repeat split. Qed.

Theorem separate_check (d : TM_Delta) start e :
  reaches (tm_base d) start e ->
  (~exists f, forall p, lreach (tm_base d) start e p ->
       lrec (tm_base d) p = f (lbase (tm_base d) p)) /\
  (~exists f, forall p, lreach (tm_base d) start e p ->
       lledger (tm_base d) p = f (lbase (tm_base d) p)).
Proof.
  intro hit. split.
  - exact (lift_record_independent _ _ _ hit).
  - exact (lift_ledger_independent _ _ _ hit).
Qed.

Import DeclaredInterface FiniteTrialCode.
Section DialogueObservations.
Context {Button Reading Reply S : Type} (d : @Desk Button Reading Reply S).
Definition trial s (w : list Button) := eq (dialogue d s w).

(* The interface permits every fixed finite word as a trial, and the
   observer can ask any predicate of its complete response. *)
Theorem indistinguishable_by_all_trials s t :
  same_trials d s t <->
  forall w C, guarantee _ (trial s w) C <-> guarantee _ (trial t w) C.
Proof.
  split.
  - intros same w C. unfold trial. now rewrite same.
  - intros all w. apply eq_sym.
    exact (proj1 (proj1 (same_guarantees_iff_same_outcomes _ _ _) (all w) _) eq_refl).
Qed.
End DialogueObservations.

Print Assumptions count_recovers_tick.
Print Assumptions stopped_photographs.
Print Assumptions separate_check.
Print Assumptions indistinguishable_by_all_trials.
