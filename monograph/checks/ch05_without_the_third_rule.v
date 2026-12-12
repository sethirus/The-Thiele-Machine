(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its dimension, cups and record as Boolean tests on the Coq standard
   library alone and does not import the foundation chain. *)
(** Taking the third rule away.

    Chapter five's dimensions follow two rules: every place is at or below
    itself, and if one place is at or below a second and the second at or
    below a third, the first is at or below the third.  The third rule you
    might expect says two places each at or below the other are the same
    place.  Without it the cups can miss moves.  A cup is a line across the
    dimension, "has the record reached at least this place?".

      level_places_leave_the_same_cups_up
                       on any dimension, two places each at or below the
                       other leave exactly the same cups up.
      a_step_between_level_places_turns_up_no_cup
                       so a step from one of them to the other turns up no
                       cup, whatever the step does to the record.
      side_le_refl, side_le_trans, left_and_right_sit_level
                       the chapter's case: two places, left and right, on
                       one rung, so the two rules hold, each is at or below
                       the other, and they're different.
      the_swap_moves_on_every_step
                       a record that swaps between them moves every step.
      no_cup_ever_moves
                       and no cup ever moves.
      the_toll_asks_nothing_of_the_swap
                       so the toll asks nothing: a price of nothing on the
                       swap meets it.
      the_swap_never_settles_anything
                       and no run of the swap, from any start, turns up a
                       cup, so it isn't a Thiele machine.

    Put the third rule back and the cups tell exactly where the record is:
    that's with_no_two_level_places_the_lines_give_back_the_places in
    ch09_lines_and_dimension.v. *)

From Coq Require Import Bool Arith.

Section AnyDimension.

Variable A : Type.
Variable le : A -> A -> bool.
(** Only the second rule is needed here. *)
Hypothesis le_trans : forall x y z, le x y = true -> le y z = true -> le x z = true.

(** The cup at a: has the record reached at least a? *)
Definition cup (a r : A) : bool := le a r.

Theorem level_places_leave_the_same_cups_up : forall x y,
  le x y = true -> le y x = true -> forall a, cup a x = cup a y.
Proof.
  intros x y Hxy Hyx a. unfold cup.
  destruct (le a x) eqn:Ex.
  - symmetry. exact (le_trans a x y Ex Hxy).
  - destruct (le a y) eqn:Ey; [| reflexivity].
    rewrite (le_trans a y x Ey Hyx) in Ex. discriminate.
Qed.

Theorem a_step_between_level_places_turns_up_no_cup : forall x y,
  le x y = true -> le y x = true -> forall a, cup a x = false -> cup a y = false.
Proof.
  intros x y Hxy Hyx a H. rewrite <- (level_places_leave_the_same_cups_up x y Hxy Hyx a). exact H.
Qed.

End AnyDimension.

(** * Left and right *)

Inductive side := left | right.

(* SAFE: both places sit on the same rung on purpose; that is what taking the
   third rule away allows, and it's the case the chapter works. *)
Definition rung (x : side) : nat := match x with left => 0 | right => 0 end.

(** At or below: on a rung no higher. *)
Definition side_le (x y : side) : bool := Nat.leb (rung x) (rung y).

Lemma side_le_refl : forall x, side_le x x = true.
Proof. intros []; reflexivity. Qed.

Lemma side_le_trans : forall x y z, side_le x y = true -> side_le y z = true -> side_le x z = true.
Proof. intros [] [] [] _ _; reflexivity. Qed.

Theorem left_and_right_sit_level :
  side_le left right = true /\ side_le right left = true /\ left <> right.
Proof. split; [reflexivity | split; [reflexivity | discriminate]]. Qed.

Definition swap (x : side) : side := match x with left => right | right => left end.

Theorem the_swap_moves_on_every_step : forall x, swap x <> x.
Proof. intros [] H; discriminate H. Qed.

Theorem no_cup_ever_moves : forall a x, cup side side_le a (swap x) = cup side side_le a x.
Proof.
  intros a []; symmetry;
    apply (level_places_leave_the_same_cups_up side side_le side_le_trans); reflexivity.
Qed.

(** The toll on the dimension: a step that turns up some cup costs at least
    one. *)
Definition meets_toll (price : nat) : Prop :=
  forall a x, cup side side_le a x = false -> cup side side_le a (swap x) = true -> 1 <= price.

Theorem the_toll_asks_nothing_of_the_swap : meets_toll 0.
Proof. intros a x H1 H2. rewrite no_cup_ever_moves, H1 in H2. discriminate. Qed.

(** A Thiele machine needs some run that settles something: a cup down at
    the start and up later.  No run of the swap has one. *)
Theorem the_swap_never_settles_anything : forall n x a,
  cup side side_le a (Nat.iter n swap x) = cup side side_le a x.
Proof.
  induction n as [| n IH]; intros x a; simpl; [reflexivity |].
  rewrite no_cup_ever_moves. apply IH.
Qed.

Corollary no_run_of_the_swap_turns_up_a_cup :
  ~ exists n x a, cup side side_le a x = false /\ cup side side_le a (Nat.iter n swap x) = true.
Proof.
  intros [n [x [a [H1 H2]]]]. rewrite the_swap_never_settles_anything, H1 in H2. discriminate.
Qed.

Print Assumptions level_places_leave_the_same_cups_up.
Print Assumptions a_step_between_level_places_turns_up_no_cup.
Print Assumptions side_le_refl.
Print Assumptions side_le_trans.
Print Assumptions left_and_right_sit_level.
Print Assumptions the_swap_moves_on_every_step.
Print Assumptions no_cup_ever_moves.
Print Assumptions the_toll_asks_nothing_of_the_swap.
Print Assumptions the_swap_never_settles_anything.
Print Assumptions no_run_of_the_swap_turns_up_a_cup.
