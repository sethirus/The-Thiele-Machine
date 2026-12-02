(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   states its own machines, prices and conditions as hypotheses and uses only
   the Coq standard library, so it does not import the foundation chain. *)
(** Chapter twenty-three, bolting two together: which readings of a pair obey
    the toll.  Coq 8.18, standard library only, no axioms.

    Two machines side by side, each with a box, rA and rB.  A move of the
    pair is a move of one of them.  R is any yes-or-no reading of the pair.

      no_rise_without_a_part_obeys_the_toll
          a sufficient test, for any prices that obey the parts' tolls: if R
          only goes up on a step where the box of the machine that moved goes
          up, the pair's prices obey the toll for R
      the_test_by_move_name
          the exact test, under the cheapest prices the parts allow (one on a
          move that raises its own box somewhere, nothing on the rest): the
          pair obeys the toll for R exactly when every move that raises R
          somewhere raises its own box somewhere
      a_rise_with_no_part_rising_can_still_obey
          four states beside one: R goes up on a step where neither box does,
          R never comes down, and the pair still obeys the toll, because the
          move that raised R raises its own box from another state *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Pair.
  Variables SA SB MA MB : Type.
  Variable stepA : SA -> MA -> SA.
  Variable stepB : SB -> MB -> SB.
  Variable rA : SA -> bool.
  Variable rB : SB -> bool.

  Definition pmove := (MA + MB)%type.
  Definition pstep (p : SA * SB) (m : pmove) : SA * SB :=
    match m with inl a => (stepA (fst p) a, snd p) | inr b => (fst p, stepB (snd p) b) end.

  Variable R : SA * SB -> bool.

  (* the box of the machine that moved goes up on this step *)
  Definition its_part_rises (p : SA * SB) (m : pmove) : Prop :=
    match m with
    | inl a => rA (fst p) = false /\ rA (stepA (fst p) a) = true
    | inr b => rB (snd p) = false /\ rB (stepB (snd p) b) = true
    end.

  Section AnyPrices.
    Variable costA : MA -> nat.
    Variable costB : MB -> nat.
    Hypothesis A_toll : forall x a, rA x = false -> rA (stepA x a) = true -> 1 <= costA a.
    Hypothesis B_toll : forall y b, rB y = false -> rB (stepB y b) = true -> 1 <= costB b.
    Definition pcost (m : pmove) : nat := match m with inl a => costA a | inr b => costB b end.

    Theorem no_rise_without_a_part_obeys_the_toll :
      (forall p m, R p = false -> R (pstep p m) = true -> its_part_rises p m) ->
      forall p m, R p = false -> R (pstep p m) = true -> 1 <= pcost m.
    Proof.
      intros H p m H0 H1. specialize (H p m H0 H1).
      destruct m as [a|b]; simpl in *; destruct H as [Ha Hb].
      - exact (A_toll _ _ Ha Hb).
      - exact (B_toll _ _ Ha Hb).
    Qed.
  End AnyPrices.

  (* a move raises its own box somewhere *)
  Definition raisesA (a : MA) : Prop := exists x, rA x = false /\ rA (stepA x a) = true.
  Definition raisesB (b : MB) : Prop := exists y, rB y = false /\ rB (stepB y b) = true.
  Hypothesis raisesA_dec : forall a, {raisesA a} + {~ raisesA a}.
  Hypothesis raisesB_dec : forall b, {raisesB b} + {~ raisesB b}.

  (* the cheapest prices the parts allow *)
  Definition cheapA (a : MA) : nat := if raisesA_dec a then 1 else 0.
  Definition cheapB (b : MB) : nat := if raisesB_dec b then 1 else 0.
  Definition cheap (m : pmove) : nat := match m with inl a => cheapA a | inr b => cheapB b end.

  Lemma cheapA_obeys : forall x a, rA x = false -> rA (stepA x a) = true -> 1 <= cheapA a.
  Proof.
    intros x a H0 H1. unfold cheapA. destruct (raisesA_dec a) as [_|N]; [lia|].
    exfalso. apply N. exists x. split; assumption.
  Qed.

  Lemma cheapB_obeys : forall y b, rB y = false -> rB (stepB y b) = true -> 1 <= cheapB b.
  Proof.
    intros y b H0 H1. unfold cheapB. destruct (raisesB_dec b) as [_|N]; [lia|].
    exfalso. apply N. exists y. split; assumption.
  Qed.

  Definition raises_its_own (m : pmove) : Prop :=
    match m with inl a => raisesA a | inr b => raisesB b end.
  Definition raises_the_pair (m : pmove) : Prop :=
    exists p, R p = false /\ R (pstep p m) = true.

  Theorem the_test_by_move_name :
    (forall p m, R p = false -> R (pstep p m) = true -> 1 <= cheap m) <->
    (forall m, raises_the_pair m -> raises_its_own m).
  Proof.
    split.
    - intros H m [p [H0 H1]]. specialize (H p m H0 H1).
      destruct m as [a|b]; simpl in *.
      + unfold cheapA in H. destruct (raisesA_dec a) as [Y|_]; [exact Y | lia].
      + unfold cheapB in H. destruct (raisesB_dec b) as [Y|_]; [exact Y | lia].
    - intros H p m H0 H1.
      assert (Hm : raises_its_own m) by (apply H; exists p; split; assumption).
      destruct m as [a|b]; simpl in *.
      + unfold cheapA. destruct (raisesA_dec a) as [_|N]; [lia | contradiction].
      + unfold cheapB. destruct (raisesB_dec b) as [_|N]; [lia | contradiction].
  Qed.
End Pair.

(* Four states beside one.  The first machine has one move: a goes to b, b
   stays, c goes to d, d stays.  Its box is up on b only.  The second machine
   has one state and one move that stays.  The pair is read as "the first is
   on b or on d". *)
Inductive four := qa | qb | qc | qd.
Definition step4 (s : four) (_ : unit) : four :=
  match s with qa => qb | qb => qb | qc => qd | qd => qd end.
Definition box4 (s : four) : bool := match s with qb => true | _ => false end.
Definition step1 (s : unit) (_ : unit) : unit := s.
Definition box1 (_ : unit) : bool := false.
Definition on_b_or_d (p : four * unit) : bool :=
  match fst p with qb | qd => true | _ => false end.

Lemma the_move_raises_its_own_box : raisesA four unit step4 box4 tt.
Proof. exists qa. split; reflexivity. Qed.

Theorem a_rise_with_no_part_rising_can_still_obey :
  (* R goes up from (c, .) with neither box going up *)
  (on_b_or_d (qc, tt) = false /\
   on_b_or_d (pstep four unit unit unit step4 step1 (qc, tt) (inl tt)) = true /\
   box4 qc = false /\ box4 (step4 qc tt) = false) /\
  (* R never comes down *)
  (forall p m, on_b_or_d p = true ->
     on_b_or_d (pstep four unit unit unit step4 step1 p m) = true) /\
  (* every move that raises R somewhere raises its own box somewhere *)
  (forall m, raises_the_pair four unit unit unit step4 step1 on_b_or_d m ->
     raises_its_own four unit unit unit step4 step1 box4 box1 m).
Proof.
  split; [repeat split|split].
  - intros [s []] [[]|[]]; destruct s; simpl; intro H; try discriminate; reflexivity.
  - intros [[]|[]] [[s []] [H0 H1]].
    + exact the_move_raises_its_own_box.
    + unfold on_b_or_d, pstep in H0, H1. simpl in H0, H1. rewrite H0 in H1. discriminate H1.
Qed.

Print Assumptions no_rise_without_a_part_obeys_the_toll.
Print Assumptions the_test_by_move_name.
Print Assumptions a_rise_with_no_part_rising_can_still_obey.
