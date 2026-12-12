(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Chapter fourteen: one cell with its reset wire, and the same cell with the
    wire cut.
    Coq 8.18, standard library only, no axioms.

    The cell is down (false) or up (true).  Set makes the new state the old
    state or up, so both states go to up; reset sends both to down.  A reading gives each state a level, and the
    levels can be in any order that follows a chain.

      with_the_wire_nothing_settles
          if neither set nor reset ever lowers the reading, down and up read
          the same each way round, and neither move ever raises it
      with_the_wire_cut_it_settles_once
          with set alone and down read below up: set never lowers the
          reading, raises it from down, leaves up where it is, and lands both
          states on up *)
From Coq Require Import Bool.

Definition set (b : bool) : bool := orb b true.
Definition reset (b : bool) : bool := andb b false.

Section AnyReading.
  Variable L : Type.
  Variable le : L -> L -> Prop.
  Hypothesis le_trans : forall a b c, le a b -> le b c -> le a c.
  Variable reading : bool -> L.
  Hypothesis set_never_lowers : forall b, le (reading b) (reading (set b)).
  Hypothesis reset_never_lowers : forall b, le (reading b) (reading (reset b)).

  Theorem with_the_wire_nothing_settles :
    le (reading false) (reading true) /\ le (reading true) (reading false) /\
    (forall b, le (reading (set b)) (reading b)) /\
    (forall b, le (reading (reset b)) (reading b)).
  Proof.
    pose proof (set_never_lowers false) as Hup.
    pose proof (reset_never_lowers true) as Hdown.
    simpl in Hup, Hdown.
    repeat split; try assumption.
    - intros [|]; simpl; [exact (le_trans _ _ _ Hdown Hup) | exact Hdown].
    - intros [|]; simpl; [exact Hup | exact (le_trans _ _ _ Hup Hdown)].
  Qed.
End AnyReading.

(* the wire cut: set is the only move, and down reads below up *)
Definition at_or_below (a b : bool) : Prop := a = false \/ b = true.

Theorem with_the_wire_cut_it_settles_once :
  (forall b, at_or_below b (set b)) /\
  ~ at_or_below (set false) false /\
  set true = true /\
  set false = set true /\ false <> true.
Proof.
  repeat split.
  - intro b. right. destruct b; reflexivity.
  - unfold at_or_below. simpl. intros [H|H]; discriminate.
  - discriminate.
Qed.

Print Assumptions with_the_wire_nothing_settles.
Print Assumptions with_the_wire_cut_it_settles_once.
