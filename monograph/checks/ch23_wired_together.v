(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   states its own machines, prices and conditions as hypotheses and uses only
   the Coq standard library, so it does not import the foundation chain. *)
(** Chapter twenty-three: two pieces of what wiring machines together does.
    Coq 8.18, standard library only, no axioms.

    The first piece.  A whole with states S and moves I, and a part with
    states S', moves I', a price c' and a reading r' that never comes down
    and obeys the toll.  The whole shows its part through fS, and every step
    of the whole is carried in the part by a run of the part's own moves
    (fI), which may be empty.

      wiring_keeps_what_a_part_owes
          read on the whole, the part's reading never comes down, and a step
          of the whole that raises it is carried by a run that cost at least
          one

    The second piece.  A latch A feeds a copier B: one move stamps A up, the
    other sets B to whatever A holds.  The pair is read as "both are up".

      both_up_never_comes_down      that reading never comes down
      the_copy_settles_both_up      from A up and B down, the copy raises it
      the_copy_lands_two_on_one     and two states land on one there
      a_copier_alone_settles_nothing
          the copier by itself, handed either value, has no reading that
          never comes down and ever goes up, so any price on it obeys the toll
      wired_in_the_copy_must_cost   any price that obeys the toll for "both
                                    are up" charges the copy at least one *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Carried.
Variables (S I S' I' R : Type) (d : S -> I -> S) (d' : S' -> I' -> S').
Variables (le : R -> R -> Prop) (r' : S' -> R) (c' : S' -> I' -> nat).
Hypothesis le_refl : forall x, le x x.
Hypothesis le_trans : forall x y z, le x y -> le y z -> le x z.
Hypothesis le_dec : forall x y, {le x y} + {~ le x y}.

Fixpoint run' (l : list I') (x : S') : S' := match l with [] => x | j :: l' => run' l' (d' x j) end.
Fixpoint cost' (l : list I') (x : S') : nat :=
  match l with [] => 0 | j :: l' => c' x j + cost' l' (d' x j) end.

Variables (fS : S -> S') (fI : S -> I -> list I').
Hypothesis carried : forall s i, run' (fI s i) (fS s) = fS (d s i).

Hypothesis part_never_comes_down : forall x j, le (r' x) (r' (d' x j)).
Hypothesis part_toll : forall x j, ~ le (r' (d' x j)) (r' x) -> c' x j >= 1.

Lemma along : forall l x, le (r' x) (r' (run' l x)) /\ (cost' l x = 0 -> le (r' (run' l x)) (r' x)).
Proof.
  induction l as [|j l IH]; intro x; simpl.
  - split; [apply le_refl | intros _; apply le_refl].
  - destruct (IH (d' x j)) as [A B]. split.
    + eapply le_trans; [apply part_never_comes_down | exact A].
    + intro H0. assert (Hj : c' x j = 0) by lia. assert (Hl : cost' l (d' x j) = 0) by lia.
      eapply le_trans; [exact (B Hl)|].
      destruct (le_dec (r' (d' x j)) (r' x)) as [L|L]; [exact L|].
      specialize (part_toll x j L). lia.
Qed.

Theorem wiring_keeps_what_a_part_owes :
  (forall s i, le (r' (fS s)) (r' (fS (d s i)))) /\
  (forall s i, ~ le (r' (fS (d s i))) (r' (fS s)) -> cost' (fI s i) (fS s) >= 1).
Proof.
  split.
  - intros s i. rewrite <- carried. apply along.
  - intros s i Hn. destruct (cost' (fI s i) (fS s)) eqn:E; [|lia].
    exfalso. apply Hn. rewrite <- carried. apply (proj2 (along (fI s i) (fS s))). exact E.
Qed.
End Carried.

(* A latch A feeds a copier B.  A state is (A, B); the move true stamps A up,
   the move false sets B to what A holds. *)
Definition wired (st : bool * bool) (m : bool) : bool * bool :=
  if m then (true, snd st) else (fst st, fst st).

Definition both_up (st : bool * bool) : bool := fst st && snd st.

Theorem both_up_never_comes_down : forall st m, Bool.le (both_up st) (both_up (wired st m)).
Proof. intros [a b] [|]; destruct a, b; simpl; auto. Qed.

Theorem the_copy_settles_both_up :
  both_up (true, false) = false /\ both_up (wired (true, false) false) = true.
Proof. split; reflexivity. Qed.

Theorem the_copy_lands_two_on_one :
  (true, false) <> (true, true) /\ wired (true, false) false = wired (true, true) false.
Proof. split; [discriminate | reflexivity]. Qed.

(* The copier by itself, handed either value: the move "set to v" sends every
   b to v.  A reading that never comes down under those moves is at the same
   level everywhere, so no move ever raises it. *)
Theorem a_copier_alone_settles_nothing : forall (R : Type) (le : R -> R -> Prop) (r : bool -> R),
  (forall b v : bool, le (r b) (r v)) ->
  forall b v : bool, le (r v) (r b).
Proof. intros R le r H b v. apply H. Qed.

Theorem wired_in_the_copy_must_cost : forall c : bool -> nat,
  (forall st m, both_up st = false -> both_up (wired st m) = true -> c m >= 1) -> c false >= 1.
Proof. intros c H. apply (H (true, false) false); reflexivity. Qed.

Print Assumptions wiring_keeps_what_a_part_owes.
Print Assumptions both_up_never_comes_down.
Print Assumptions the_copy_lands_two_on_one.
Print Assumptions a_copier_alone_settles_nothing.
Print Assumptions wired_in_the_copy_must_cost.
