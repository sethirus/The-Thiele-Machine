(* Chapter 8. The witness belongs to the first raise in a finite execution.
   One arbitrary claim is fixed. No truth assumption is made on its checker
   until the second theorem. *)
From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Section Established.
Context {State Button : Type} (step : State -> Button -> State)
        (mark : State -> bool) (passes : State -> Button -> Prop)
        (untouched : Button -> Prop).
Fixpoint follow (x : State) (word : list Button) :=
  match word with [] => x | i :: w => follow (step x i) w end.

Lemma split_run x u v :
  follow x (u ++ v) = follow (follow x u) v.
Proof. revert x. induction u; simpl; auto. Qed.

Lemma first_raise x word :
  mark x = false -> mark (follow x word) = true ->
  exists u i v, word = u ++ i :: v /\ mark (follow x u) = false /\
                         mark (step (follow x u) i) = true.
Proof.
  revert x. induction word as [|b word IH]; intros x start finish.
  - simpl in finish. congruence.
  - destruct (mark (step x b)) eqn:E.
    + exists [], b, word. auto.
    + destruct (IH _ E finish) as [u [i [v [-> H]]]].
      exists (b::u), i, v. simpl. auto.
Qed.

Variable x : State.
Hypothesis clean : mark x = false.
Hypothesis established : forall u i,
  mark (follow x u) = false -> mark (step (follow x u) i) = true ->
  exists p c mid, u = p ++ c :: mid /\ passes (follow x p) c /\ Forall untouched mid.

Theorem marked_history word (up : mark (follow x word) = true) :
  exists p c mid i v, word = p ++ c :: mid ++ i :: v /\
      passes (follow x p) c /\ Forall untouched mid /\
      mark (follow x (p ++ c :: mid)) = false /\
      mark (step (follow x (p ++ c :: mid)) i) = true.
Proof.
  destruct (first_raise x word clean up) as [u [i [v [E [before after]]]]].
  destruct (established u i before after) as [p [c [mid [-> [ok free]]]]].
  exists p,c,mid,i,v. rewrite E, <- app_assoc. simpl. auto.
Qed.

Theorem true_at_raise (P : State -> Prop)
    (sound : forall s i, passes s i -> P s)
    (checked : forall s i, passes s i -> P s -> P (step s i))
    (unchanged : forall s i, untouched i -> P s -> P (step s i))
    u i (down : mark (follow x u) = false) (up : mark (step (follow x u) i) = true) :
    P (follow x u).
Proof.
  destruct (established u i down up) as [p [c [mid [-> [ok free]]]]].
  rewrite split_run. simpl.
  assert (H : P (step (follow x p) c)) by (apply checked; auto; eapply sound; eauto).
  assert (go : forall s, P s -> P (follow s mid)).
  { clear H down up. induction free as [|b rest keep _ IH]; intros s good; simpl.
    - exact good.
    - apply IH. apply unchanged; assumption. }
  apply go. exact H.
Qed.
End Established.
Print Assumptions marked_history.
Print Assumptions true_at_raise.

(* For each n the observations can be different, and they only need
   to work at positions strictly below n. No infinite decoding stream. *)
From Minimal Require Import Representation.
Section Rounds.
Context {State : Type}.
Variable n : nat.
Variable finish : list bool -> State.
Variable read : State -> nat -> bool.
Hypothesis reports : forall bits j, length bits = n -> j < n ->
  read (finish bits) j = nth j bits false.

Lemma recover bits (size : length bits = n) :
  map (read (finish bits)) (seq 0 n) = bits.
Proof.
  apply nth_ext with (d:=false) (d':=false).
  - rewrite map_length, seq_length. auto.
  - intros i bound. rewrite map_length, seq_length in bound.
    rewrite (nth_indep _ false (read (finish bits) 0)) by
        (rewrite map_length, seq_length; auto).
    rewrite map_nth, seq_nth by auto. simpl. apply reports; auto.
Qed.

Theorem rounds_capacity (cover : list State) (all : forall s, In s cover) :
  2^n <= length cover.
Proof.
  eapply independent_profiles_capacity with (observation:=fun _ : State => tt)
    (decode:=fun s => map (read s) (seq 0 n)) (representative:=finish) (b:=tt).
  - intros bits size. split; [reflexivity|apply recover; assumption].
  - intros s _. apply all.
Qed.
End Rounds.

Theorem no_fixed_room {State : Type} (finish : nat -> list bool -> State)
    (read : nat -> State -> nat -> bool)
    (reports : forall n bits j, length bits = n -> j < n ->
          read n (finish n bits) j = nth j bits false) :
    ~ exists cover : list State, forall s, In s cover.
Proof.
  intros [cover all]. set (n:=S (length cover)).
  pose proof (rounds_capacity n (finish n) (read n) (reports n) cover all).
  assert (forall k, k < 2^k) by (induction k; simpl; lia).
  specialize (H0 n). unfold n in *. lia.
Qed.
Print Assumptions rounds_capacity.
Print Assumptions no_fixed_room.

Require Import UniversalCertificationCost.
(* Locate the actual charged instruction, even if the flag later falls. *)
Theorem charged_edge (C : CertificationSystem) x w :
  cs_cert C x = false -> cs_cert C (cs_run C w x) = true ->
  exists u i v, w = u ++ i :: v /\ cs_cert C (cs_run C u x) = false /\
   cs_cert C (cs_step C (cs_run C u x) i) = true /\ 1 <= cs_cost C i.
Proof.
  assert (E : forall l s, follow (cs_step C) s l = cs_run C l s).
  { induction l; intros; simpl; auto. }
  intros A B. rewrite <- E in B.
  destruct (first_raise (cs_step C) (cs_cert C) x w A B) as (u&i&v&D&H&K).
  rewrite E in H,K. exists u,i,v. repeat split; auto.
  exact (cs_cert_costs C _ _ H K).
Qed.
