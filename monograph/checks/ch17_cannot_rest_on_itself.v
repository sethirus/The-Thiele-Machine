(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, box, checks and conditions as hypotheses and uses only the Coq standard library, so
   it does not import the foundation chain. *)
(** Chapter seventeen: an established box that never comes down can't rest
    on itself.

    The machine is any machine with a box: states, moves, a step, and a box
    that reads up or down.  Some moves are checks of a claim ([check_of]);
    the checker's answer on a claim at a state is [says_yes]; and each claim
    is about some part of the state ([about]).  A run is a list of moves
    from a start; the state at tick k is the state after its first k moves
    ([at_tick]), and the box goes up at tick j when it reads down at tick j
    and up at tick j + 1 ([raises_at]).

    Established is chapter eight's condition, read on a run: the box goes
    up only right after a passing check of that very claim, with nothing
    the claim is about changed in between ([established_on]).  The check
    may be the very move that raises the box.  The box never comes down
    when no move takes it from up to down ([never_comes_down]).  Honest is
    the half of an honest check the argument needs: the check says no when
    its claim is false ([honest]).

      up_stays_up, it_goes_up_at_most_once,
      from_a_clean_start_an_up_box_went_up_exactly_once
                                a box that never comes down goes up at most
                                once on a run, and from a clean start, if it
                                is up at the end, it went up exactly once.
      the_check_behind_it_ran_while_it_was_down
                                for an established box that never comes
                                down, the passing check behind each raise
                                ran at a tick when the box was still down.
      it_cannot_rest_on_itself  so a claim whose check can pass only with the
                                box already up is never the claim the box
                                goes up on.
      it_is_grounded, an_honest_box_cannot_rest_on_itself,
      this_box_is_up_is_never_what_it_went_up_on
                                with a check that says no when its claim is
                                false, the claim behind each raise was true
                                at a tick when the box was down, so no claim
                                whose truth needs the box already up is the
                                claim the box went up on; the claim "this
                                box is up" is one.
      raising_only_on_a_passing_check_is_established,
      an_honest_box_goes_up_on_a_claim_that_does_not_need_it,
      a_check_that_reads_the_wrong_thing_lets_it_rest_on_itself
                                a box raised only by a passing check is
                                established on every run.  On a two-part
                                machine, a box that never comes down goes
                                up honestly on "the flag is up"; and with
                                the same move read as a check of "the box
                                is up", a check that reads the flag instead
                                lets the box go up on a claim whose truth
                                needs it up.  The truth form needs the
                                honest check.

    The chapter's sentence "no claim whose truth needs the box already up
    can be the claim the box went up on" holds with a check that says no
    when its claim is false; without that, only the form about the check
    holds ([it_cannot_rest_on_itself]), and the last example shows why. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Box.

Variables (St I C D : Type).
Variable step : St -> I -> St.
Variable box : St -> bool.
Variable check_of : I -> option C.
Variable says_yes : C -> St -> bool.
Variable about : C -> St -> D.

Fixpoint run (tr : list I) (s : St) : St :=
  match tr with
  | [] => s
  | i :: rest => run rest (step s i)
  end.

(** The state after the first k moves of the run. *)
Definition at_tick (s0 : St) (tr : list I) (k : nat) : St := run (firstn k tr) s0.

Lemma at_tick_zero : forall s0 tr, at_tick s0 tr 0 = s0.
Proof. reflexivity. Qed.

Lemma at_tick_cons : forall s0 i tr k, at_tick s0 (i :: tr) (S k) = at_tick (step s0 i) tr k.
Proof. reflexivity. Qed.

Lemma at_tick_succ : forall tr s0 k,
  at_tick s0 tr (S k) =
    match nth_error tr k with
    | Some i => step (at_tick s0 tr k) i
    | None => at_tick s0 tr k
    end.
Proof.
  induction tr as [| i tr IH]; intros s0 k.
  - unfold at_tick. simpl. destruct k; reflexivity.
  - destruct k as [| k].
    + reflexivity.
    + rewrite at_tick_cons. rewrite IH. simpl nth_error. rewrite <- at_tick_cons. reflexivity.
Qed.

Lemma at_tick_end : forall s0 tr, at_tick s0 tr (length tr) = run tr s0.
Proof. intros s0 tr. unfold at_tick. rewrite firstn_all. reflexivity. Qed.

Definition raises_at (s0 : St) (tr : list I) (j : nat) : Prop :=
  j < length tr /\ box (at_tick s0 tr j) = false /\ box (at_tick s0 tr (S j)) = true.

(** At tick k the move is a check of claim c, and it passes. *)
Definition passing_check_at (c : C) (s0 : St) (tr : list I) (k : nat) : Prop :=
  exists i, nth_error tr k = Some i /\ check_of i = Some c /\
            says_yes c (at_tick s0 tr k) = true.

(** Chapter eight's condition: up only right after a passing check of that
    very claim, nothing it's about changed in between. *)
Definition established_on (c : C) (s0 : St) (tr : list I) : Prop :=
  forall j, raises_at s0 tr j ->
    exists k, k <= j /\ passing_check_at c s0 tr k /\
      forall m, k <= m -> m <= j -> about c (at_tick s0 tr m) = about c (at_tick s0 tr k).

Definition never_comes_down : Prop :=
  forall s i, box s = true -> box (step s i) = true.

Lemma up_stays_up : never_comes_down ->
  forall s0 tr k m, k <= m -> box (at_tick s0 tr k) = true -> box (at_tick s0 tr m) = true.
Proof.
  intros Hdown s0 tr k m Hkm Hk. induction Hkm as [| m Hkm IH]; [exact Hk |].
  rewrite at_tick_succ. destruct (nth_error tr m); [apply Hdown |]; exact IH.
Qed.

Theorem it_goes_up_at_most_once : never_comes_down ->
  forall s0 tr j1 j2, raises_at s0 tr j1 -> raises_at s0 tr j2 -> j1 = j2.
Proof.
  intros Hdown s0 tr j1 j2 [_ [D1 U1]] [_ [D2 U2]].
  destruct (Nat.lt_trichotomy j1 j2) as [H | [H | H]]; [| exact H |].
  - assert (box (at_tick s0 tr j2) = true) by (apply (up_stays_up Hdown s0 tr (S j1)); [lia | exact U1]).
    congruence.
  - assert (box (at_tick s0 tr j1) = true) by (apply (up_stays_up Hdown s0 tr (S j2)); [lia | exact U2]).
    congruence.
Qed.

Lemma an_up_end_went_up : forall tr s0,
  box s0 = false -> box (run tr s0) = true -> exists j, raises_at s0 tr j.
Proof.
  induction tr as [| i tr IH]; intros s0 H0 H1; simpl in H1; [congruence |].
  destruct (box (step s0 i)) eqn:Hi.
  - exists 0. unfold raises_at. simpl. repeat split; [lia | exact H0 | exact Hi].
  - destruct (IH (step s0 i) Hi H1) as [j [Hlt [Hd Hu]]].
    exists (S j). unfold raises_at. rewrite !at_tick_cons. simpl. repeat split; [lia | exact Hd | exact Hu].
Qed.

Theorem from_a_clean_start_an_up_box_went_up_exactly_once : never_comes_down ->
  forall s0 tr, box s0 = false -> box (run tr s0) = true ->
    exists j, raises_at s0 tr j /\ forall j', raises_at s0 tr j' -> j' = j.
Proof.
  intros Hdown s0 tr H0 H1. destruct (an_up_end_went_up tr s0 H0 H1) as [j Hj].
  exists j. split; [exact Hj |]. intros j' Hj'. apply (it_goes_up_at_most_once Hdown s0 tr j' j Hj' Hj).
Qed.

Theorem the_check_behind_it_ran_while_it_was_down :
  forall c s0 tr j, never_comes_down -> established_on c s0 tr -> raises_at s0 tr j ->
    exists k, k <= j /\ passing_check_at c s0 tr k /\ box (at_tick s0 tr k) = false.
Proof.
  intros c s0 tr j Hdown Hest Hj.
  destruct (Hest j Hj) as [k [Hkj [Hcheck _]]].
  exists k. split; [exact Hkj |]. split; [exact Hcheck |].
  destruct (box (at_tick s0 tr k)) eqn:Hk; [| reflexivity].
  destruct Hj as [_ [Hdj _]]. rewrite (up_stays_up Hdown s0 tr k j Hkj Hk) in Hdj. discriminate.
Qed.

Theorem it_cannot_rest_on_itself :
  forall c s0 tr, never_comes_down -> established_on c s0 tr ->
    (forall s, says_yes c s = true -> box s = true) ->
    forall j, ~ raises_at s0 tr j.
Proof.
  intros c s0 tr Hdown Hest Hneeds j Hj.
  destruct (the_check_behind_it_ran_while_it_was_down c s0 tr j Hdown Hest Hj)
    as [k [_ [[i [_ [_ Hyes]]] Hk]]].
  rewrite (Hneeds _ Hyes) in Hk. discriminate.
Qed.

(** * With a check that says no when its claim is false *)

Variable holds : C -> St -> Prop.

Definition honest (c : C) : Prop := forall s, says_yes c s = true -> holds c s.

Definition needs_the_box_up (c : C) : Prop := forall s, holds c s -> box s = true.

Theorem it_is_grounded :
  forall c s0 tr j, never_comes_down -> honest c -> established_on c s0 tr -> raises_at s0 tr j ->
    exists k, k <= j /\ holds c (at_tick s0 tr k) /\ box (at_tick s0 tr k) = false.
Proof.
  intros c s0 tr j Hdown Hhon Hest Hj.
  destruct (the_check_behind_it_ran_while_it_was_down c s0 tr j Hdown Hest Hj)
    as [k [Hkj [[i [_ [_ Hyes]]] Hk]]].
  exists k. split; [exact Hkj |]. split; [apply Hhon; exact Hyes | exact Hk].
Qed.

Theorem an_honest_box_cannot_rest_on_itself :
  forall c s0 tr, never_comes_down -> honest c -> needs_the_box_up c ->
    established_on c s0 tr -> forall j, ~ raises_at s0 tr j.
Proof.
  intros c s0 tr Hdown Hhon Hneeds Hest j Hj.
  destruct (it_is_grounded c s0 tr j Hdown Hhon Hest Hj) as [k [_ [Hholds Hk]]].
  rewrite (Hneeds _ Hholds) in Hk. discriminate.
Qed.

(** A box raised only by a passing check, at the tick of the check, is
    established on every run. *)
Theorem raising_only_on_a_passing_check_is_established : forall c,
  (forall s i, box s = false -> box (step s i) = true ->
     check_of i = Some c /\ says_yes c s = true) ->
  forall s0 tr, established_on c s0 tr.
Proof.
  intros c Hraise s0 tr j [Hlt [Hd Hu]].
  destruct (nth_error tr j) as [i |] eqn:Hi.
  - rewrite at_tick_succ, Hi in Hu. destruct (Hraise _ _ Hd Hu) as [Hc Hy].
    exists j. split; [lia |]. split.
    + exists i. split; [exact Hi |]. split; assumption.
    + intros m H1 H2. assert (m = j) by lia. subst m. reflexivity.
  - apply nth_error_None in Hi. lia.
Qed.

End Box.

Arguments run {St I} step tr s.
Arguments at_tick {St I} step s0 tr k.
Arguments raises_at {St I} step box s0 tr j.
Arguments passing_check_at {St I C} step check_of says_yes c s0 tr k.
Arguments established_on {St I C D} step box check_of says_yes about c s0 tr.
Arguments never_comes_down {St I} step box.
Arguments honest {St C} says_yes holds c.
Arguments needs_the_box_up {St C} box holds c.

(** "This box is up", the claim "this sentence is certified" would like
    to be, read with a check that says no when it's false. *)
Theorem this_box_is_up_is_never_what_it_went_up_on :
  forall (St I C D : Type) (step : St -> I -> St) (box : St -> bool) (check_of : I -> option C)
         (says_yes : C -> St -> bool) (about : C -> St -> D) (c : C) (s0 : St) (tr : list I),
    never_comes_down step box ->
    honest says_yes (fun _ s => box s = true) c ->
    established_on step box check_of says_yes about c s0 tr ->
    forall j, ~ raises_at step box s0 tr j.
Proof.
  intros St I C D step box check_of says_yes about c s0 tr Hdown Hhon Hest.
  apply (an_honest_box_cannot_rest_on_itself St I C D step box check_of says_yes about
           (fun _ s => box s = true) c s0 tr Hdown Hhon); [| exact Hest].
  intros s H. exact H.
Qed.

(** * A box on a machine of two parts *)

(** The state is a box and a flag; the one move checks, by reading the
    flag, and raises the box when the check passes. *)
Inductive claim : Type := the_flag_is_up | the_box_is_up.

Inductive move : Type := check_and_raise.

Definition two_box (s : bool * bool) : bool := fst s.

Definition reads_the_flag (_ : claim) (s : bool * bool) : bool := snd s.

Definition two_step (s : bool * bool) (_ : move) : bool * bool :=
  (fst s || reads_the_flag the_flag_is_up s, snd s).

Definition two_holds (c : claim) (s : bool * bool) : Prop :=
  match c with
  | the_flag_is_up => snd s = true
  | the_box_is_up => fst s = true
  end.

(** The move read as a check of claim c. *)
Definition labeled (c : claim) (_ : move) : option claim := Some c.

Definition whole_state (_ : claim) (s : bool * bool) : bool * bool := s.

Lemma two_never_comes_down : never_comes_down two_step two_box.
Proof. intros [b f] [] H. unfold two_box in *. simpl in *. rewrite H. reflexivity. Qed.

Lemma two_established : forall c s0 tr,
  established_on two_step two_box (labeled c) reads_the_flag whole_state c s0 tr.
Proof.
  intro c. apply raising_only_on_a_passing_check_is_established.
  intros [b f] [] H0 H1. unfold two_box, two_step, reads_the_flag in *. simpl in *.
  subst b. simpl in H1. split; [reflexivity | exact H1].
Qed.

Lemma it_goes_up_from_a_down_box_with_the_flag_up :
  raises_at two_step two_box (false, true) [check_and_raise] 0.
Proof. unfold raises_at. simpl. repeat split; lia. Qed.

Theorem an_honest_box_goes_up_on_a_claim_that_does_not_need_it :
  never_comes_down two_step two_box /\
  established_on two_step two_box (labeled the_flag_is_up) reads_the_flag whole_state
    the_flag_is_up (false, true) [check_and_raise] /\
  honest reads_the_flag two_holds the_flag_is_up /\
  ~ needs_the_box_up two_box two_holds the_flag_is_up /\
  raises_at two_step two_box (false, true) [check_and_raise] 0.
Proof.
  split; [exact two_never_comes_down |]. split; [apply two_established |].
  split; [intros s H; exact H |]. split.
  - intro H. specialize (H (false, true) eq_refl). discriminate.
  - exact it_goes_up_from_a_down_box_with_the_flag_up.
Qed.

Theorem a_check_that_reads_the_wrong_thing_lets_it_rest_on_itself :
  never_comes_down two_step two_box /\
  established_on two_step two_box (labeled the_box_is_up) reads_the_flag whole_state
    the_box_is_up (false, true) [check_and_raise] /\
  needs_the_box_up two_box two_holds the_box_is_up /\
  ~ honest reads_the_flag two_holds the_box_is_up /\
  raises_at two_step two_box (false, true) [check_and_raise] 0.
Proof.
  split; [exact two_never_comes_down |]. split; [apply two_established |].
  split; [intros s H; exact H |]. split.
  - intro H. specialize (H (false, true) eq_refl). discriminate.
  - exact it_goes_up_from_a_down_box_with_the_flag_up.
Qed.

Print Assumptions at_tick_zero.
Print Assumptions at_tick_cons.
Print Assumptions at_tick_succ.
Print Assumptions at_tick_end.
Print Assumptions up_stays_up.
Print Assumptions it_goes_up_at_most_once.
Print Assumptions an_up_end_went_up.
Print Assumptions from_a_clean_start_an_up_box_went_up_exactly_once.
Print Assumptions the_check_behind_it_ran_while_it_was_down.
Print Assumptions it_cannot_rest_on_itself.
Print Assumptions it_is_grounded.
Print Assumptions an_honest_box_cannot_rest_on_itself.
Print Assumptions raising_only_on_a_passing_check_is_established.
Print Assumptions this_box_is_up_is_never_what_it_went_up_on.
Print Assumptions two_never_comes_down.
Print Assumptions two_established.
Print Assumptions it_goes_up_from_a_down_box_with_the_flag_up.
Print Assumptions an_honest_box_goes_up_on_a_claim_that_does_not_need_it.
Print Assumptions a_check_that_reads_the_wrong_thing_lets_it_rest_on_itself.
