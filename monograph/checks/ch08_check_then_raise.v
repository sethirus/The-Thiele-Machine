(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states chapter eight's check-then-raise machine on the Coq standard library
   alone and does not import the foundation chain. *)
(** A raise only after a check that passed, with nothing touched in between.

    Chapter eight's table has three moves.  WRITE replaces the thing and
    clears the mark the check left.  CHECK leaves a mark when the claim holds
    of the thing now.  RAISE puts the record up only if the mark is there.
    On every run from a clean start, if the record is up, then somewhere
    earlier a CHECK passed, and no WRITE happened between that CHECK and the
    RAISE that followed it. *)
Require Import List Bool.
Import ListNotations.

Section CheckThenRaise.
Variable T : Type.
Variable P : T -> bool.

Inductive move : Type := Write (t : T) | Check | Raise.

Record state : Type := mk { thing : T; marked : bool; up : bool }.

Definition step (s : state) (m : move) : state :=
  match m with
  | Write t => mk t false (up s)
  | Check => mk (thing s) (marked s || P (thing s)) (up s)
  | Raise => mk (thing s) (marked s) (up s || marked s)
  end.

Fixpoint run (s : state) (tr : list move) : state :=
  match tr with
  | [] => s
  | m :: tr' => run (step s m) tr'
  end.

Lemma run_app : forall tr1 tr2 s, run s (tr1 ++ tr2) = run (run s tr1) tr2.
Proof. induction tr1; intros; simpl; auto. Qed.

Definition no_write (tr : list move) : Prop :=
  forall t, ~ In (Write t) tr.

Definition clean (t : T) : state := mk t false false.

(** The mark is honest: whenever it is there, a CHECK passed on the thing
    that is there now, and no WRITE has happened since. *)
Definition mark_honest (t0 : T) (tr : list move) : Prop :=
  marked (run (clean t0) tr) = true ->
  exists tr1 tr2, tr = tr1 ++ Check :: tr2 /\
    P (thing (run (clean t0) tr1)) = true /\ no_write tr2.

(** The record is honest: whenever it is up, a RAISE happened with the mark
    there, and so a CHECK passed before it with no WRITE in between. *)
Definition up_honest (t0 : T) (tr : list move) : Prop :=
  up (run (clean t0) tr) = true ->
  exists tr1 tr2 tr3, tr = tr1 ++ Check :: tr2 ++ Raise :: tr3 /\
    P (thing (run (clean t0) tr1)) = true /\ no_write tr2.

Lemma no_write_nil : no_write [].
Proof. intros t H. inversion H. Qed.

Lemma no_write_snoc : forall tr m, no_write tr -> (forall t, m <> Write t) -> no_write (tr ++ [m]).
Proof.
  intros tr m H Hm t Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Hin | []]].
  - exact (H t Hin).
  - exact (Hm t Hin).
Qed.

Lemma both_honest : forall t0 tr, mark_honest t0 tr /\ up_honest t0 tr.
Proof.
  intros t0 tr. induction tr using rev_ind.
  - split; intro H; simpl in H; discriminate.
  - destruct IHtr as [IHm IHu]. unfold mark_honest, up_honest in *.
    rewrite run_app. simpl. destruct x as [t | |].
    + (* WRITE: mark cleared, record carried *)
      split.
      * intro H. simpl in H. discriminate.
      * intro H. simpl in H. destruct (IHu H) as [tr1 [tr2 [tr3 [Heq [HP Hnw]]]]].
        exists tr1, tr2, (tr3 ++ [Write t]). rewrite Heq. rewrite <- app_assoc. simpl.
        rewrite <- app_assoc. auto.
    + (* CHECK *)
      split.
      * intro H. simpl in H. apply orb_true_iff in H. destruct H as [H | H].
        -- destruct (IHm H) as [tr1 [tr2 [Heq [HP Hnw]]]].
           exists tr1, (tr2 ++ [Check]). rewrite Heq, <- app_assoc. simpl. split; auto. split; auto.
           apply no_write_snoc; auto. intros t Hc. discriminate.
        -- exists tr, []. split; auto. split; auto. apply no_write_nil.
      * intro H. simpl in H. destruct (IHu H) as [tr1 [tr2 [tr3 [Heq [HP Hnw]]]]].
        exists tr1, tr2, (tr3 ++ [Check]). rewrite Heq, <- app_assoc. simpl. rewrite <- app_assoc. auto.
    + (* RAISE *)
      split.
      * intro H. simpl in H. destruct (IHm H) as [tr1 [tr2 [Heq [HP Hnw]]]].
        exists tr1, (tr2 ++ [Raise]). rewrite Heq, <- app_assoc. simpl. split; auto. split; auto.
        apply no_write_snoc; auto. intros t Hc. discriminate.
      * intro H. simpl in H. apply orb_true_iff in H. destruct H as [H | H].
        -- destruct (IHu H) as [tr1 [tr2 [tr3 [Heq [HP Hnw]]]]].
           exists tr1, tr2, (tr3 ++ [Raise]). rewrite Heq, <- app_assoc. simpl. rewrite <- app_assoc. auto.
        -- destruct (IHm H) as [tr1 [tr2 [Heq [HP Hnw]]]].
           exists tr1, tr2, []. rewrite Heq, <- app_assoc. simpl. auto.
Qed.

(** The theorem the page states. *)
Theorem a_raise_follows_a_passing_check_with_nothing_touched : forall t0 tr,
  up (run (clean t0) tr) = true ->
  exists tr1 tr2 tr3, tr = tr1 ++ Check :: tr2 ++ Raise :: tr3 /\
    P (thing (run (clean t0) tr1)) = true /\ no_write tr2.
Proof. intros t0 tr. exact (proj2 (both_honest t0 tr)). Qed.

(** And the thing checked is the thing raised on: with no WRITE between the
    CHECK and the RAISE, the thing at the RAISE is the thing at the CHECK. *)
Lemma thing_unchanged_without_write : forall s tr, no_write tr -> thing (run s tr) = thing s.
Proof.
  intros s tr. revert s. induction tr as [| m tr IH]; intros s Hnw; simpl; auto.
  destruct m as [t | |].
  - exfalso. apply (Hnw t). left. reflexivity.
  - rewrite IH; auto. intros t Hin. apply (Hnw t). right. exact Hin.
  - rewrite IH; auto. intros t Hin. apply (Hnw t). right. exact Hin.
Qed.

Theorem the_thing_raised_on_is_the_thing_checked : forall t0 tr1 tr2,
  no_write tr2 ->
  thing (run (clean t0) (tr1 ++ Check :: tr2)) = thing (run (clean t0) tr1).
Proof.
  intros t0 tr1 tr2 Hnw. rewrite run_app. simpl.
  rewrite thing_unchanged_without_write; auto.
Qed.
End CheckThenRaise.
