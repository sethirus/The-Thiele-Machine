(** Each premise of the root is needed.

    Root.v proves three parts for any Thiele machine.  Each part has a
    premise beyond the definition's clauses, or uses one of them.  Here is
    a machine for each that drops the premise and loses the conclusion.

      the_switch_returns    a reading that can fall: a switch raises its
                            reading and the next press brings the run back
                            to where it began, so no_return needs growth.
      the_counter_merges_nothing
                            a Thiele machine in endless room with no
                            merging instruction at all, so the merge of
                            toll_on_the_merge needs a finite closed room.
      the_latch_stays_in_two_states
                            a Thiele machine whose instruction merges: every
                            run from its start stays inside two states, so
                            room_for_turns needs that no instruction merges. *)
From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import Root.
Import ListNotations.

Definition switch : AxSys bool two_pre :=
  mk_axsys bool two_pre bool unit (fun b _ => negb b) (fun _ => 1) (fun b => b).

Theorem the_switch_returns :
  ~ ax_grows (X:=switch) /\
  ~ bp_le two_pre (ax_rec bool two_pre switch (ax_run (X:=switch) [tt] false)) false /\
  ax_run (X:=switch) [tt] (ax_run (X:=switch) [tt] false) = false.
Proof.
  split; [|split].
  - intro g. specialize (g true tt). cbn in g.
    discriminate (proj1 (two_le true false) g eq_refl).
  - cbn. rewrite two_le. intro h. discriminate (h eq_refl).
  - reflexivity.
Qed.

Definition counter : AxSys nat nat_pre :=
  mk_axsys nat nat_pre nat unit (fun n _ => S n) (fun _ => 1) (fun n => n).

Theorem the_counter_merges_nothing :
  ax_thiele counter (fun n => n = 0) /\ forall i, ax_step_injective counter i.
Proof.
  split; [split; [|split]|].
  - intros s i _. simpl. lia.
  - intros s i. cbn. apply (proj2 (nat_pre_le _ _)). lia.
  - exists 0, [tt]. split; [reflexivity|]. cbn. rewrite nat_pre_le. lia.
  - intros [] a b same. simpl in same. lia.
Qed.

Definition latch : AxSys bool two_pre :=
  mk_axsys bool two_pre bool unit (fun _ _ => true) (fun _ => 1) (fun b => b).

Theorem the_latch_stays_in_two_states :
  ax_thiele latch (fun b => b = false) /\
  ~ ax_step_injective latch tt /\
  forall x w, exists row T, NoDup row /\
    (forall n, n <= T -> In (turns latch w n x) row) /\ ~ (T + 1 <= length row).
Proof.
  split; [split; [|split]|split].
  - intros s i _. simpl. lia.
  - intros s i. cbn. apply (proj2 (two_le _ _)). intros _. reflexivity.
  - exists false, [tt]. split; [reflexivity|]. cbn. rewrite two_le.
    intro h. discriminate (h eq_refl).
  - intro inj. discriminate (inj false true eq_refl).
  - intros x w. exists [false; true], 2. split.
    + constructor; [simpl; intuition discriminate|constructor; [simpl; tauto|constructor]].
    + split; [|simpl; lia].
      intros n _. destruct (turns latch w n x); simpl; tauto.
Qed.

Print Assumptions the_switch_returns.
Print Assumptions the_counter_merges_nothing.
Print Assumptions the_latch_stays_in_two_states.
