(* The question about a GIVEN size. An exhausted search is not a proof.
   The option result makes that case observable. We prove it cannot occur. *)
From Coq Require Import List Arith Lia.
Require Import ch16_reusable_drawer.
Import ListNotations ReusableDrawer.

Section Limit.
Context {Stop : Type}.
Variable board : list Stop.
Hypothesis listed : forall v, In v board.
Variable into : Stop -> list Stop.
Variable k w : nat.
Hypothesis positive : 0 < k.
Variable initial : Stop -> nat.
Let at_tick := run into k initial.
Let picture t := map (at_tick t) board.
Let options := snapshots w (length board).

Fixpoint scan (fuel t : nat) (seen : list (list nat)) : option bool :=
  match fuel with
  | 0 => None
  | S left' =>
      let row := picture t in
      if forallb (fun x => x <=? w) row then
        if in_dec (list_eq_dec Nat.eq_dec) row seen then Some true
        else scan left' (S t) (row :: seen)
      else Some false
  end.

Lemma repeats i t (E : picture i = picture t) :
    forall a v, at_tick (i+a) v = at_tick (t+a) v.
Proof.
  induction a as [|a IH]; intros v.
  - rewrite !Nat.add_0_r. eapply same_snapshot; [exact E|apply listed].
  - rewrite !Nat.add_succ_r. change
      (rounded_room (arrivals (at_tick (i+a)) (into v)) k =
       rounded_room (arrivals (at_tick (t+a)) (into v)) k).
    f_equal. induction (into v) as [|p ps H]; simpl; [reflexivity|now rewrite IH, H].
Qed.

Lemma fit t :
  forallb (fun x => x <=? w) (picture t) = true <-> forall v, at_tick t v <= w.
Proof.
  rewrite forallb_forall. split.
  - intros H v. apply Nat.leb_le, H, in_map, listed.
  - intros H x I. apply in_map_iff in I as [v [<- _]]. apply Nat.leb_le, H.
Qed.

Definition fits := forall t v, at_tick t v <= w.

Lemma scan_spec fuel t seen :
  length options < fuel + length seen ->
  NoDup seen -> incl seen options ->
  (forall row, In row seen -> exists i, i < t /\ picture i = row) ->
  (forall i, i < t -> forall v, at_tick i v <= w) ->
  (scan fuel t seen = Some true /\ fits) \/
  (scan fuel t seen = Some false /\ ~fits).
Proof.
  revert t seen. induction fuel as [|fuel IH]; intros t seen room unique sub old safe.
  - pose proof (NoDup_incl_length unique sub). lia.
  - simpl. destruct (forallb (fun x => x <=? w) (picture t)) eqn:test.
    + pose proof (proj1 (fit t) test) as ok. destruct (in_dec (list_eq_dec Nat.eq_dec) (picture t) seen) as [again|new].
      * left. split; [reflexivity|]. destruct (old _ again) as [i [lt E]].
        unfold fits. intro j. induction j using lt_wf_ind. intro v.
        destruct (lt_dec j t) as [early|late]; [apply safe, early|].
        replace j with (t + (j-t)) by lia. rewrite <- (repeats i t E).
        apply H. lia.
      * apply IH.
        -- simpl. lia.
        -- constructor; assumption.
        -- intros row [<-|I]; [exact (listed_snapshot k positive w _ ok board) | apply sub, I].
        -- intros row [<-|I]; [exists t; auto|].
           destruct (old _ I) as [i [lt eq]]. exists i. split; [lia|assumption].
        -- intros i lt. destruct (Nat.eq_dec i t); [subst; exact ok|apply safe; lia].
    + right. split; [reflexivity|]. intro H.
      pose proof (proj2 (fit t) (H t)). congruence.
Qed.

Definition check_width := scan (S (length options)) 0 [].

Theorem width_decided :
  check_width <> None /\ (check_width = Some true <-> fits) /\
  (check_width = Some false <-> ~fits).
Proof.
  pose proof (scan_spec (S (length options)) 0 [] ltac:(simpl; lia)
     (NoDup_nil _) ltac:(intros x H; inversion H)
     ltac:(intros x H; inversion H) ltac:(intros i H; lia)) as H.
  unfold check_width. destruct H as [[E F]|[E F]]; rewrite E; intuition congruence.
Qed.
End Limit.
Print Assumptions width_decided.

Require Import UniversalCertificationCost.
(* An accepting width decision covers each future of the machine. *)
Section Concrete.
Variable C : CertificationSystem.
Variable board : list (cs_state C).
Hypothesis all : forall s, In s board.
Variable into : cs_state C -> list (cs_state C).
Variable k w : nat.
Variable initial : cs_state C -> nat.
Theorem all_futures (positive : 0 < k) :
  check_width board into k w initial = Some true <->
  forall t s u, run into k initial t (cs_run C u s) <= w.
Proof.
  destruct (width_decided board all into k w positive initial) as [_ [E _]].
  rewrite E. split.
  - intros H t s u. apply H.
  - intros H t s. specialize (H t s []). simpl in H.
    (* The number of steps in the room recurrence is independent of the trial. *)
    exact H.
Qed.
End Concrete.
