(** RewindGeneral: the general statement inside the model, and what points
    are enough for inside the model.

      rewind_safe_iff_vacuous     a requirement "never pass through all of
                                  these states in one history" holds against
                                  the rewinding holder from s exactly when
                                  one of the states is not reachable from s
                                  at all.
      kept_gate_invariant         for ANY record kept beside ANY base (so
                                  beside the rewinding base): what the
                                  record's own update preserves, every run
                                  preserves.
      first_decide_wins           the write-once register (Herlihy's
                                  consensus object, Plotkin's sticky bit)
                                  beside any base: once a value is in, every
                                  later read in every run returns it.
      cups_at_most_k              a row of k two-point latches gates a
                                  procedure at most k times in any run.
      row_shut_is_absorbing, row_point_stays
                                  a row of points, once every one is shut,
                                  never changes: n points hold one choice
                                  among 2^n.

      whole_machine_restored_equivocates, point_lift_restored_whole_equivocates
                                  a holder who restores the WHOLE state of
                                  a machine with a point for its reading,
                                  record included, shows both answers; the
                                  member predicate does not stop it.
      free_point_holds_the_choice_but_is_not_thiele
                                  the same lift with a free closing move
                                  keeps non-equivocation and fails only the
                                  toll: the toll is idle in the capability
                                  theorems.

    Scope.  One holder, deterministic moves, the record outside the
    restorable state by construction.  No secrecy is modelled: every
    record here is readable.  No probability, no cryptography. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele.
From Kernel Require Import ShadowLift.
From Kernel Require Import Rewind.

(** * The requirements rewinding breaks *)

Theorem rewind_safe_iff_vacuous : forall (B : Base) s (ts : list (bs_st B)),
  (~ exists run, forall t, In t ts -> exists v, visits (rw B) run (s, s) (t, v)) <->
  (~ forall t, In t ts -> breach B s t).
Proof.
  intros B s ts. pose proof (rewind_sees_exactly_reachable B s ts) as [H1 H2].
  split; intros H C; apply H; auto.
Qed.

(** * Any record kept beside any base *)

Section Kept.

Variable B : Base.
Variable R : Type.                    (* the record *)
Variable C : Type.                    (* the record's own moves *)
Variable upd : R -> C -> R.
Variable deliver : R -> C -> bs_st B -> bs_st B.

Inductive gmove : Type :=
| GBase (i : bs_mv B)
| GAct (c : C).

Definition gstep (p : bs_st B * R) (m : gmove) : bs_st B * R :=
  match m with
  | GBase i => (bs_step B (fst p) i, snd p)
  | GAct c => (deliver (snd p) c (fst p), upd (snd p) c)
  end.

Fixpoint grun (tr : list gmove) (p : bs_st B * R) : bs_st B * R :=
  match tr with
  | [] => p
  | m :: rest => grun rest (gstep p m)
  end.

(** What the record's own update preserves, every run preserves: the base
    moves, whatever they are, do not touch the record. *)
Theorem kept_gate_invariant : forall (Inv : R -> Prop),
  (forall r c, Inv r -> Inv (upd r c)) ->
  forall tr p, Inv (snd p) -> Inv (snd (grun tr p)).
Proof.
  intros Inv H tr. induction tr as [| m rest IH]; intros p Hp; [exact Hp |].
  simpl. apply IH. destruct m; simpl; [exact Hp | apply H; exact Hp].
Qed.

End Kept.

Arguments GBase {B C} i.
Arguments GAct {B C} c.

(** * The write-once register *)

Section WriteOnce.

Variable B : Base.
Variable V : Type.
Variable deliver : option V -> V -> bs_st B -> bs_st B.

Definition decide (r : option V) (v : V) : option V :=
  match r with None => Some v | Some _ => r end.

(** Once a value is in, it is the value after every run, restores
    included when B is a rewinding base. *)
Theorem first_decide_wins : forall v tr p,
  snd p = Some v -> snd (grun B (option V) V decide deliver tr p) = Some v.
Proof.
  intros v tr p H.
  apply (kept_gate_invariant B (option V) V decide deliver (fun r => r = Some v)); [| exact H].
  intros r c ->. reflexivity.
Qed.

(** Two reads at two moments of one run, both after some value is in,
    return the same value. *)
Theorem all_readers_agree : forall v tr1 tr2 p,
  snd (grun B (option V) V decide deliver tr1 p) = Some v ->
  snd (grun B (option V) V decide deliver tr2
         (grun B (option V) V decide deliver tr1 p)) = Some v.
Proof. intros. apply first_decide_wins. assumption. Qed.

End WriteOnce.

(** * A row of k cups: at most k times *)

Section Cups.

Variable B : Base.
Variable k : nat.
Variable run_it : bs_st B -> bs_st B.   (* the gated procedure *)

Definition cup_upd (r : nat) (_ : unit) : nat := if r <? k then S r else r.
Definition cup_deliver (r : nat) (_ : unit) (b : bs_st B) : bs_st B :=
  if r <? k then run_it b else b.

Fixpoint cup_fired (tr : list (@gmove B unit)) (p : bs_st B * nat) : nat :=
  match tr with
  | [] => 0
  | m :: rest =>
      (match m with GAct _ => if snd p <? k then 1 else 0 | GBase _ => 0 end)
      + cup_fired rest (gstep B nat unit cup_upd cup_deliver p m)
  end.

Theorem cups_at_most_k : forall tr p,
  snd p <= k -> cup_fired tr p + snd p <= k.
Proof.
  induction tr as [| m rest IH]; intros [b r] H; simpl in *; [lia |].
  destruct m as [i | c]; simpl.
  - specialize (IH (bs_step B b i, r) H). simpl in IH. lia.
  - unfold cup_upd. destruct (r <? k) eqn:E.
    + apply Nat.ltb_lt in E. specialize (IH (cup_deliver r c b, S r)). simpl in IH. lia.
    + specialize (IH (cup_deliver r c b, r) H). simpl in IH. lia.
Qed.

End Cups.

(** * A row of points holds one choice among many *)

Section Row.

Variable B : Base.
Variable deliver : list latch_state -> (nat * closing) -> bs_st B -> bs_st B.

Fixpoint close_at (r : list latch_state) (i : nat) (c : closing) : list latch_state :=
  match r, i with
  | [], _ => []
  | x :: rest, 0 => close x c :: rest
  | x :: rest, S j => x :: close_at rest j c
  end.

Definition row_upd (r : list latch_state) (m : nat * closing) : list latch_state :=
  close_at r (fst m) (snd m).

Definition all_shut (r : list latch_state) : Prop := Forall (fun x => x <> open_both) r.

Lemma close_at_shut : forall r i c, all_shut r -> close_at r i c = r.
Proof.
  induction r as [| x rest IH]; intros i c H; [reflexivity |].
  inversion H as [| ? ? Hx Hrest]; subst. destruct i as [| j]; simpl.
  - destruct x; [contradiction | reflexivity | reflexivity].
  - rewrite IH; [reflexivity | exact Hrest].
Qed.

(** Once every point in the row is shut, the row is the same after every
    run. *)
Theorem row_shut_is_absorbing : forall r0 tr p,
  snd p = r0 -> all_shut r0 ->
  snd (grun B (list latch_state) (nat * closing) row_upd deliver tr p) = r0.
Proof.
  intros r0 tr p H Hs.
  apply (kept_gate_invariant B _ _ row_upd deliver (fun r => r = r0)); [| exact H].
  intros r c ->. unfold row_upd. apply close_at_shut. exact Hs.
Qed.

(** Each point in the row, once shut, stays as it shut, whatever is done to
    the rest of the row and to the base. *)
Theorem row_point_stays : forall i x tr p,
  x <> open_both -> nth_error (snd p) i = Some x ->
  nth_error (snd (grun B (list latch_state) (nat * closing) row_upd deliver tr p)) i = Some x.
Proof.
  intros i x tr p Hx H.
  apply (kept_gate_invariant B _ _ row_upd deliver (fun r => nth_error r i = Some x)); [| exact H].
  clear H p tr. intros r [j c]. unfold row_upd. simpl. revert i j.
  induction r as [| y rest IH]; intros i j H; [destruct i; discriminate |].
  destruct i as [| i'], j as [| j']; simpl in *.
  - injection H as ->. destruct x; [contradiction | reflexivity | reflexivity].
  - exact H.
  - exact H.
  - apply IH. exact H.
Qed.

End Row.


(** * The hostile case: a Thiele machine restored whole *)

Lemma brun_ax_base : forall (A : Type) (P : BPre A) (X : AxSys A P) tr s,
  brun (ax_base X) tr s = ax_run (X := X) tr s.
Proof. intros A P X tr. induction tr as [| i rest IH]; intro s; simpl; [reflexivity | apply IH]. Qed.

(** Any system with a point for its reading, a Thiele machine or not: a
    holder who can save and restore its WHOLE state, record included, shows
    both answers whenever both are reachable.  The member predicate does
    not stop this; only a record outside what the holder restores does. *)
Theorem whole_machine_restored_equivocates :
  forall (X : AxSys latch_state point_pre) (s : ax_state _ _ X) trA trB,
  ax_rec _ _ X (ax_run (X := X) trA s) = closed_is ->
  ax_rec _ _ X (ax_run (X := X) trB s) = closed_isnt ->
  exists run, equivocates (rw (ax_base X)) (fun p => ax_rec _ _ X (fst p)) run (s, s).
Proof.
  intros X s trA trB HA HB. eexists.
  apply (base_equivocates (ax_base X) (ax_rec _ _ X) s trA trB);
    rewrite brun_ax_base; assumption.
Qed.

(** In particular the point lift itself, which is a Thiele machine
    (point_lift_is_thiele), equivocates when its whole state is restored. *)
Theorem point_lift_restored_whole_equivocates :
  forall (B : Base) ok deliver see (b : bs_st B) l,
  ok close_is b = true -> ok close_isnt b = true ->
  exists run,
    equivocates (rw (ax_base (plift B ok deliver see)))
      (fun p => prec B (fst p)) run ((b, open_both, l), (b, open_both, l)).
Proof.
  intros B ok deliver see b l HA HB.
  apply (whole_machine_restored_equivocates (plift B ok deliver see) (b, open_both, l)
           [PClose close_is] [PClose close_isnt]); simpl.
  - rewrite HA. reflexivity.
  - rewrite HB. reflexivity.
Qed.

(** The toll is idle in every capability theorem: the same lift with a
    free closing move has the same step, so shut_stays_shut, no_two_answers
    and at_most_once hold of it word for word (none of them mentions
    [pcost]); it is the toll that fails. *)
Definition free_plift (B : Base) ok deliver see : AxSys latch_state point_pre :=
  mk_axsys latch_state point_pre (PState B) (pmove B)
    (pstep B ok deliver see) (fun _ => 0) (prec B).

Theorem free_point_holds_the_choice_but_is_not_thiele :
  forall (B : Base) ok deliver see,
  (forall run p0 pre1 post1 pre2 post2,
     run = pre1 ++ post1 -> run = pre2 ++ post2 ->
     ~ (prec B (ax_run (X := free_plift B ok deliver see) pre1 p0) = closed_is /\
        prec B (ax_run (X := free_plift B ok deliver see) pre2 p0) = closed_isnt)) /\
  (forall b starts, ok close_is b = true ->
     ~ ax_thiele (free_plift B ok deliver see) starts).
Proof.
  intros B ok deliver see. split.
  - intros run p0 pre1 post1 pre2 post2. exact (no_two_answers B ok deliver see run p0 pre1 post1 pre2 post2).
  - intros b starts Hb [Ha _].
    assert (Hex : ax_exits (X := free_plift B ok deliver see) (b, open_both, 0) (PClose close_is)).
    { unfold ax_exits, bp_le. simpl. rewrite Hb. simpl. discriminate. }
    specialize (Ha _ _ Hex). simpl in Ha. lia.
Qed.

Print Assumptions rewind_safe_iff_vacuous.
Print Assumptions kept_gate_invariant.
Print Assumptions first_decide_wins.
Print Assumptions all_readers_agree.
Print Assumptions cups_at_most_k.
Print Assumptions row_shut_is_absorbing.
Print Assumptions row_point_stays.
Print Assumptions whole_machine_restored_equivocates.
Print Assumptions point_lift_restored_whole_equivocates.
Print Assumptions free_point_holds_the_choice_but_is_not_thiele.
