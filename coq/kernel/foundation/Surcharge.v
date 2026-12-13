(** Surcharge: raise the prices and the machine is still a Thiele machine,
    with the same runs and the same readings.

    The price list is not fixed by the rest of the machine.  Take any system
    of the ambient class (AxCore) and keep its states, moves, step and
    reading; give each move a new price at least its old one.  The toll
    still holds, since every move that had to cost at least one still does.
    Permanence and the distinction talk only about the step and the reading,
    which are unchanged.  So a member stays a member, from the same starts,
    and every run ends where it did with the same reading.

    Adding one to every price is the case the book works through: there the
    toll holds whatever the old prices were, and a run of [n] moves costs
    [n] more.  The record-carrying form, an honest extension of a base with
    a surcharge carried in a second ledger, is NecWArgued's
    [nec_w_billed_honest].

    Results (closed):
      ax_reprice_run          the repriced system runs every list of moves
                              to the same state.
      ax_reprice_is_thiele    any Thiele machine (the toll, permanence and a
                              distinction, [ax_thiele]) stays one under any
                              price list at least as high, from the same
                              starts, with the same runs and readings.
      ax_surcharge_total      with every price raised by one, a list of
                              moves costs its old total plus its length.
      ax_surcharge_a2         with every price raised by one, the toll
                              holds whatever the old prices were.
      ax_surcharge_is_thiele  any Thiele machine stays one with every price
                              raised by one, from the same starts, with the
                              same runs and readings, and a run of n moves
                              costs n more.

    Scope.  This is the price list's freedom.  It does not say which price
    list is right; that is a choice the axioms leave open. *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele.

Section Reprice.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

(** The same system with the price list [c]. *)
Definition ax_reprice (c : ax_instr A P X -> nat) : AxSys A P :=
  mk_axsys A P (ax_state A P X) (ax_instr A P X) (ax_step A P X) c (ax_rec A P X).

Lemma ax_reprice_run :
  forall c tr s, ax_run (X := ax_reprice c) tr s = ax_run (X := X) tr s.
Proof.
  intros c. induction tr as [| i rest IH]; intro s; simpl; [reflexivity | apply IH].
Qed.

Variable starts : ax_state A P X -> Prop.

Theorem ax_reprice_is_thiele :
  forall c, (forall i, ax_cost A P X i <= c i) ->
  ax_thiele X starts ->
  ax_thiele (ax_reprice c) starts /\
  (forall tr s, ax_run (X := ax_reprice c) tr s = ax_run (X := X) tr s) /\
  (forall tr s, ax_rec A P (ax_reprice c) (ax_run (X := ax_reprice c) tr s) =
                ax_rec A P X (ax_run (X := X) tr s)).
Proof.
  intros c Hc [Ha [Hg [s [tr [Hs Hd]]]]].
  split; [| split; [exact (ax_reprice_run c) |]].
  - split; [| split].
    + intros s' i Hex. specialize (Ha s' i Hex). specialize (Hc i).
      change (c i >= 1). lia.
    + intros s' i. exact (Hg s' i).
    + exists s, tr. split; [exact Hs |].
      change (~ bp_le P (ax_rec A P X (ax_run (X := ax_reprice c) tr s)) (ax_rec A P X s)).
      rewrite ax_reprice_run. exact Hd.
  - intros tr' s'. change (ax_rec A P X (ax_run (X := ax_reprice c) tr' s') =
                           ax_rec A P X (ax_run (X := X) tr' s')).
    rewrite ax_reprice_run. reflexivity.
Qed.

(** * Add one to every price *)

Definition ax_surcharge : AxSys A P := ax_reprice (fun i => S (ax_cost A P X i)).

Lemma ax_surcharge_total :
  forall tr, ax_total (X := ax_surcharge) tr = ax_total (X := X) tr + length tr.
Proof.
  induction tr as [| i rest IH]; simpl; [reflexivity |].
  rewrite IH. change (ax_cost A P ax_surcharge i) with (S (ax_cost A P X i)).
  rewrite Nat.add_succ_r, Nat.add_assoc. reflexivity.
Qed.

(** The toll holds for the surcharged system with no hypothesis on X. *)
Lemma ax_surcharge_a2 : ax_a2 (X := ax_surcharge).
Proof. intros s i _. change (S (ax_cost A P X i) >= 1). lia. Qed.

Theorem ax_surcharge_is_thiele :
  ax_thiele X starts ->
  ax_thiele ax_surcharge starts /\
  (forall tr s, ax_run (X := ax_surcharge) tr s = ax_run (X := X) tr s) /\
  (forall tr s, ax_rec A P ax_surcharge (ax_run (X := ax_surcharge) tr s) =
                ax_rec A P X (ax_run (X := X) tr s)) /\
  (forall tr, ax_total (X := ax_surcharge) tr = ax_total (X := X) tr + length tr).
Proof.
  intros H.
  destruct (ax_reprice_is_thiele (fun i => S (ax_cost A P X i)) (fun i => Nat.le_succ_diag_r _) H)
    as [Ht [Hr He]].
  split; [exact Ht | split; [exact Hr | split; [exact He | exact ax_surcharge_total]]].
Qed.

End Reprice.

Arguments ax_reprice {A P}.
Arguments ax_surcharge {A P}.
