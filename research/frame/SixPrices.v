(** Chapter 19. The printed R5 gives the move as well as the start.
    The kernel asks for a factor through the two endpoints. On THIS
    diagram that extra requirement follows from R1 alone. *)
From Coq Require Import List Arith Lia.
From Kernel Require Import NecFThreeState.
Import ListNotations.

Definition price := nec_f_st -> nec_f_mv -> nat.
Definition card (n : nat) : price := fun s m =>
  match s,m with Blank,Flip => 1 | Once,Smooth => n | _,_ => 0 end.

Definition fixed_free (p : price) : Prop :=
  forall s m, nec_f_step s m = s -> p s m = 0.

Lemma endpoints p : fixed_free p ->
  exists g, forall s m, p s m = g s (nec_f_step s m).
Proof.
  intro H. exists (fun s t => match s,t with
    | Blank,Once => p Blank Flip | Once,Twice => p Once Smooth | _,_ => 0 end).
  intros [] []; first [reflexivity | apply H; reflexivity].
Qed.

(** R2 and R3 are automatic here, R4 is the recursive sum, and
    R5 is the type of p. Prove equivalence even with endpoint R5. *)
Theorem requirements p :
  nec_f_three_reading_free p <-> fixed_free p /\ p Blank Flip = 1.
Proof.
  split.
  - intros [H [_ [_ [_ [_ E]]]]]. now split.
  - intros [H E]. exact (nec_f_three_common p H (endpoints p H) E).
Qed.

Theorem all_cards p : nec_f_three_reading_free p <->
  exists n, forall s m, p s m = card n s m.
Proof.
  rewrite requirements. split.
  - intros [H E]. exists (p Once Smooth).
    intros [] []; first [exact E | reflexivity | apply H; reflexivity].
  - intros [n H]. split.
    + intros s m. rewrite H. destruct s,m; simpl; congruence.
    + exact (H Blank Flip).
Qed.

Definition ceiling (p : price) := forall s tr,
  nec_f_total _ _ nec_f_step p s tr <= nec_f_raises _ _ nec_f_step nec_f_read s tr.

Theorem only_zero n : ceiling (card n) <-> n = 0.
Proof.
  split.
  - intro H. specialize (H Once [Smooth]). cbn in H. lia.
  - intros -> s tr. revert s. induction tr as [|m rest IH]; intro s; [reflexivity|].
    specialize (IH (nec_f_step s m)). destruct s,m; cbn in *; lia.
Qed.

Theorem two_choices s m :
  card 0 s m = nec_f_toll s m /\ card 1 s m = nec_f_merge_price s m.
Proof. destruct s,m; split; reflexivity. Qed.
