(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices and conditions as hypotheses and uses only the Coq standard library, so it
   does not import the foundation chain. *)
(** Chapter eleven: a floor and a ceiling on the not-done potential.

    The machine is any machine with a box: states, moves (buttons), a step
    that every button takes from every state, and a box that reads done or
    not done.  The potential is one on a state whose box reads not done and
    zero on one whose box reads done ([phi]).

    The floor is the potential method's condition read as the chapter reads
    it: a step's cost plus the change in potential never comes out negative
    ([floor]).  The ceiling is the other direction: a step's cost is never
    more than the potential it drops ([ceiling]).  Both are written with the
    potential after the step added on the cost side, so neither needs
    subtraction.

      the_floor_is_the_toll     the floor holds exactly when every step that
                                takes not done to done costs at least one.
      the_two_leave_one_price   with a price that can depend on where the
                                step starts, floor and ceiling together hold
                                exactly when every step that settles
                                something costs one, every other step costs
                                zero, and nothing goes back to not done.
      one_price_per_button_meets_both_only_where_nothing_goes_up,
      no_price_per_button_meets_both
                                with one price per button, floor and ceiling
                                together hold only on a machine whose box
                                never goes up: on a machine whose box ever
                                goes up, no price list per button meets both.
                                The button that settles something is charged
                                at least one by the floor, and pressed again
                                on the done state it reached, it drops no
                                potential, so the ceiling charges it zero.
      the_latch_meets_both_by_where_it_starts,
      the_latch_has_no_exact_price_per_button
                                on the latch (two boxes, one stamp) one on
                                not done and zero on done meets both, and no
                                price on the stamp alone does. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Box.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable done : S -> bool.

(** One on not done, zero on done. *)
Definition phi (s : S) : nat := if done s then 0 else 1.

(** A step settles something when it takes not done to done. *)
Definition settles (s : S) (i : I) : Prop :=
  done s = false /\ done (step s i) = true.

Section AnyPrice.

(** A price that can depend on where the step starts. *)
Variable price : S -> I -> nat.

(** The floor: cost plus the change in potential is never negative. *)
Definition floor : Prop := forall s i, phi s <= price s i + phi (step s i).

(** The ceiling: cost is never more than the potential the step drops. *)
Definition ceiling : Prop := forall s i, price s i + phi (step s i) <= phi s.

(** The toll: a step that settles something costs at least one. *)
Definition toll : Prop := forall s i, settles s i -> 1 <= price s i.

Theorem the_floor_is_the_toll : floor <-> toll.
Proof.
  unfold floor, toll, settles, phi. split.
  - intros Hf s i [H0 H1]. specialize (Hf s i). rewrite H0, H1 in Hf. lia.
  - intros Ht s i. destruct (done s) eqn:E0, (done (step s i)) eqn:E1; try lia.
    assert (1 <= price s i) by (apply Ht; split; assumption). lia.
Qed.

(** One on a step that settles something, zero on every other step, and
    nothing going back to not done. *)
Definition exact_and_permanent : Prop :=
  (forall s i, settles s i -> price s i = 1) /\
  (forall s i, ~ settles s i -> price s i = 0) /\
  (forall s i, done s = true -> done (step s i) = true).

Theorem the_two_leave_one_price : floor /\ ceiling <-> exact_and_permanent.
Proof.
  unfold floor, ceiling, exact_and_permanent, settles, phi. split.
  - intros [Hf Hc]. split; [| split].
    + intros s i [H0 H1]. specialize (Hf s i). specialize (Hc s i).
      rewrite H0, H1 in *. lia.
    + intros s i Hn. specialize (Hf s i). specialize (Hc s i).
      destruct (done s) eqn:E0, (done (step s i)) eqn:E1; try lia;
        exfalso; apply Hn; split; first [assumption | reflexivity].
    + intros s i H0. specialize (Hc s i). rewrite H0 in Hc.
      destruct (done (step s i)); [reflexivity | lia].
  - intros [Hone [Hzero Hperm]]. split.
    + intros s i. destruct (done s) eqn:E0, (done (step s i)) eqn:E1; try lia.
      rewrite (Hone s i (conj E0 E1)). lia.
    + intros s i. destruct (done s) eqn:E0.
      * rewrite (Hperm s i E0).
        assert (Hn : ~ (true = false /\ true = true)) by (intros [H _]; discriminate).
        assert (Hp : price s i = 0).
        { apply Hzero. rewrite E0, (Hperm s i E0). exact Hn. }
        lia.
      * destruct (done (step s i)) eqn:E1.
        -- rewrite (Hone s i (conj E0 E1)). lia.
        -- assert (Hp : price s i = 0).
           { apply Hzero. rewrite E0, E1. intros [_ H]. discriminate. }
           lia.
Qed.

End AnyPrice.

(** One price per button: the price is a list of numbers on the buttons,
    and a step costs its button's number wherever it starts. *)
Definition per_button (price : I -> nat) : S -> I -> nat := fun _ i => price i.

Theorem one_price_per_button_meets_both_only_where_nothing_goes_up :
  forall price : I -> nat,
    floor (per_button price) -> ceiling (per_button price) ->
    forall s i, ~ settles s i.
Proof.
  intros price Hf Hc s i [H0 H1].
  pose proof (Hf s i) as Hfs. pose proof (Hc (step s i) i) as Hct.
  unfold per_button, phi in *. rewrite H0, H1 in Hfs. rewrite H1 in Hct. lia.
Qed.

Theorem no_price_per_button_meets_both :
  (exists s i, settles s i) ->
  forall price : I -> nat, ~ (floor (per_button price) /\ ceiling (per_button price)).
Proof.
  intros [s [i Hs]] price [Hf Hc].
  exact (one_price_per_button_meets_both_only_where_nothing_goes_up price Hf Hc s i Hs).
Qed.

End Box.

Arguments phi {S} done s.
Arguments settles {S I} step done s i.
Arguments floor {S I} step done price.
Arguments ceiling {S I} step done price.
Arguments per_button {S I} price _ _.

(** * The latch *)

(** Two boxes, NO and YES, and one move, the stamp, that sends both to YES. *)
Inductive stamp_button : Type := stamp.

(* SAFE: the stamp lands on YES from both boxes on purpose; that merge is the latch. *)
Definition latch_step (b : bool) (_ : stamp_button) : bool :=
  match b with
  | false => true   (* from NO, the coin slides to YES *)
  | true => true    (* from YES, it stays in YES *)
  end.

Definition latch_done (b : bool) : bool := b.

Lemma the_stamp_settles_the_latch : settles latch_step latch_done false stamp.
Proof. split; reflexivity. Qed.

(** One on a press that starts at NO, zero on a press that starts at YES. *)
Definition latch_price (b : bool) (_ : stamp_button) : nat := if b then 0 else 1.

Theorem the_latch_meets_both_by_where_it_starts :
  floor latch_step latch_done latch_price /\ ceiling latch_step latch_done latch_price.
Proof.
  split; intros [] []; unfold latch_price, phi, latch_step, latch_done; simpl; lia.
Qed.

Theorem the_latch_has_no_exact_price_per_button :
  forall price : stamp_button -> nat,
    ~ (floor latch_step latch_done (per_button price) /\
       ceiling latch_step latch_done (per_button price)).
Proof.
  apply no_price_per_button_meets_both.
  exists false, stamp. exact the_stamp_settles_the_latch.
Qed.

Print Assumptions the_floor_is_the_toll.
Print Assumptions the_two_leave_one_price.
Print Assumptions one_price_per_button_meets_both_only_where_nothing_goes_up.
Print Assumptions no_price_per_button_meets_both.
Print Assumptions the_stamp_settles_the_latch.
Print Assumptions the_latch_meets_both_by_where_it_starts.
Print Assumptions the_latch_has_no_exact_price_per_button.
