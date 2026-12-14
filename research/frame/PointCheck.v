(** Chapter 0. Identify addresses as actual pairs, including the length proof. *)
From Coq Require Import List Eqdep_dec.
Require Import ch00_the_point.

Lemma same_address n (p q : place n) :
  proj1_sig p = proj1_sig q -> p = q.
Proof.
  destruct p as [v h], q as [w k]. simpl. intro E. subst w.
  f_equal. apply UIP_dec. decide equality.
Qed.

Lemma zero_place (p : place 0) : p = here.
Proof. apply same_address. apply zero_dimensions_have_one_place. Qed.

Lemma one_question (p q : place 0) (a b : latch_state) :
  (p,a) = (q,b) <-> a = b.
Proof. rewrite (zero_place p), (zero_place q). split; congruence. Qed.

Lemma three_reports (S : Type) (f : place 0 * latch_state -> S) p a :
  f (p,open_both) = f (here,open_both) /\
  (f (p,a) = f (here,open_both) \/ f (p,a) = f (here,closed_is) \/
   f (p,a) = f (here,closed_isnt)).
Proof. rewrite (zero_place p). destruct a; auto. Qed.

Lemma ink_is_extra n (p : place n) :
  forall a b : option bool, a <> b -> fst (p,a) = fst (p,b) /\ (p,a) <> (p,b).
Proof. intros. split; [reflexivity | congruence]. Qed.

Lemma weaker_shut :
  (forall s, is_closed (mirror_state s) = is_closed s) /\
  ~ obeys (fun s (_ : unit) => mirror_state s).
Proof.
  split. intros []; reflexivity.
  intro H. specialize (H closed_is tt ltac:(discriminate)). discriminate.
Qed.

Lemma both_moves :
  close_is <> close_isnt /\ forall c, close open_both c <> open_both /\
  close (close open_both c) c = close open_both c.
Proof. split; [discriminate|]. intros []; split; congruence || discriminate || reflexivity. Qed.

Section Charge.
Variables (I : Type) (step : latch_state -> I -> latch_state)
  (price : I -> nat) (starts : latch_state -> Prop).
Let X := mk_axsys bool two_pre latch_state I step price is_closed.
Theorem same_move : ax_thiele X starts ->
  exists s i, ax_exits (X:=X) s i /\ ~ ax_step_injective X i /\ price i >= 1.
Proof.
  intro HT. destruct (however_it_moves_two_arrows_meet I step price starts HT)
    as [s [i [Hex Hm]]].
  exists s, i. exact (conj Hex (conj Hm (proj1 HT s i Hex))).
Qed.
End Charge.

Require ch00_free_loopholes.
Lemma counted_stop (X : Type) (g : X -> option X) :
  ch00_free_loopholes.with_the_end X g None = None /\
  forall x, ch00_free_loopholes.with_the_end X g (Some x) = g x.
Proof. split; reflexivity. Qed.
