(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   states its own machine, prices and conditions as hypotheses and uses only
   the Coq standard library, so it does not import the foundation chain. *)
(** Chapter eleven: the toll read as a number no free move raises.
    Coq 8.18, standard library only, no axioms.

    A machine: states S, moves I, a step d, a price c that may depend on where
    the step starts, and a reading r into anything ordered by le, where the
    order can be decided.  Call a move free where its price is zero.  Draw a
    path from x to y out of steps taken forward and free steps taken backward.

      tolled_iff_never_drops_along_a_path
          the reading never comes down and obeys the toll exactly when it
          never drops along any such path
      a_free_move_leaves_it_where_it_was
          under both rules a free move leaves the reading at or below where it
          was, and at or above it *)
From Coq Require Import List Arith Lia Relations.
Import ListNotations.

Section Universal.
Variables (S I R : Type) (d : S -> I -> S) (c : S -> I -> nat) (le : R -> R -> Prop).
Hypothesis le_refl : forall x, le x x.
Hypothesis le_trans : forall x y z, le x y -> le y z -> le x z.
Hypothesis le_dec : forall x y, {le x y} + {~ le x y}.

(* one edge: a step forward, or a free step taken backward *)
Definition edge (x y : S) : Prop :=
  (exists i, y = d x i) \/ (exists i, x = d y i /\ c y i = 0).

Definition path : S -> S -> Prop := clos_refl_trans S edge.

Definition never_comes_down (r : S -> R) : Prop := forall s i, le (r s) (r (d s i)).
Definition toll (r : S -> R) : Prop := forall s i, ~ le (r (d s i)) (r s) -> c s i >= 1.

Theorem tolled_iff_never_drops_along_a_path : forall r : S -> R,
  (never_comes_down r /\ toll r) <-> (forall x y, path x y -> le (r x) (r y)).
Proof.
  intro r; split.
  - intros [H1 H2] x y H. induction H as [x y E| x | x y z _ IH1 _ IH2].
    + destruct E as [[i E]|[i [E Hc]]]; subst.
      * apply H1.
      * destruct (le_dec (r (d y i)) (r y)) as [L|L]; [exact L|].
        specialize (H2 y i L). lia.
    + apply le_refl.
    + eapply le_trans; eauto.
  - intros H; split.
    + intros s i. apply H. apply rt_step. left. exists i; reflexivity.
    + intros s i Hn. destruct (c s i) eqn:E; [|lia].
      exfalso. apply Hn. apply H. apply rt_step. right. exists i. split; [reflexivity|exact E].
Qed.

Corollary a_free_move_leaves_it_where_it_was : forall r : S -> R,
  never_comes_down r -> toll r ->
  forall s i, c s i = 0 -> le (r (d s i)) (r s) /\ le (r s) (r (d s i)).
Proof.
  intros r H1 H2 s i Hc. split; [|apply H1].
  destruct (le_dec (r (d s i)) (r s)) as [L|L]; [exact L|].
  specialize (H2 s i L). lia.
Qed.
End Universal.

Print Assumptions tolled_iff_never_drops_along_a_path.
Print Assumptions a_free_move_leaves_it_where_it_was.
