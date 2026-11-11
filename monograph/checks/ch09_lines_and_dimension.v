(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its order as a Boolean test on the Coq standard library alone and does
   not import the foundation chain. *)
(** The lines and the dimension: which comes first?

    Chapter nine asks whether the lines across a dimension make the dimension,
    or the dimension comes first and the lines are just where you cut it.  A
    dimension here is chapter five's: the places a record can be, with a test
    for whether one place is at or below another.  A line is a question "has the
    record reached at least this place?".  Neither comes first:

      the_lines_give_back_how_places_compare
                                one place is at or below another exactly when
                                every line the first has crossed, the second
                                has crossed too.
      with_no_two_level_places_the_lines_give_back_the_places
                                if no two different places sit level with each
                                other, two places that cross the same lines are
                                the same place.
      two_level_places_cross_every_line_together
                                where two different places do sit level, they
                                cross every line together, so the lines can't
                                tell them apart. *)

From Coq Require Import Bool Arith Lia.

Section Lines.

Variable A : Type.
(** At or below: a test that's reflexive and transitive, as in chapter five. *)
Variable le : A -> A -> bool.
Hypothesis le_refl : forall x, le x x = true.
Hypothesis le_trans : forall x y z, le x y = true -> le y z = true -> le x z = true.

(** The line at place a: has the record reached at least a? *)
Definition crosses (a r : A) : bool := le a r.

Theorem the_lines_give_back_how_places_compare : forall x y,
  le x y = true <-> (forall a, crosses a x = true -> crosses a y = true).
Proof.
  intros x y. unfold crosses. split.
  - intros Hxy a Hax. exact (le_trans a x y Hax Hxy).
  - intro H. exact (H x (le_refl x)).
Qed.

Theorem with_no_two_level_places_the_lines_give_back_the_places :
  (forall u v, le u v = true -> le v u = true -> u = v) ->
  forall x y, (forall a, crosses a x = crosses a y) -> x = y.
Proof.
  intros Hanti x y H. unfold crosses in H. apply Hanti.
  - rewrite <- (H x). apply le_refl.
  - rewrite (H y). apply le_refl.
Qed.

End Lines.

(** A dimension where places sit level: whole-number places compared by half
    their size, rounded down.  Two places sit level exactly when they halve to
    the same number: 0 and 1, 2 and 3, and so on. *)
Definition by_halves (x y : nat) : bool := Nat.leb (Nat.div2 x) (Nat.div2 y).

Theorem two_level_places_cross_every_line_together :
  (forall x, by_halves x x = true) /\
  (forall x y z, by_halves x y = true -> by_halves y z = true -> by_halves x z = true) /\
  (forall a, crosses nat by_halves a 0 = crosses nat by_halves a 1) /\ 0 <> 1.
Proof.
  unfold by_halves, crosses. split; [| split; [| split]].
  - intro x. apply Nat.leb_refl.
  - intros x y z H1 H2. apply Nat.leb_le in H1, H2. apply Nat.leb_le. lia.
  - intro a. reflexivity.
  - discriminate.
Qed.

Print Assumptions the_lines_give_back_how_places_compare.
Print Assumptions with_no_two_level_places_the_lines_give_back_the_places.
Print Assumptions two_level_places_cross_every_line_together.
