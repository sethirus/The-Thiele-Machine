(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** How long a noisy quantum memory keeps: the count taken after the tick.
    Coq 8.18, standard library only. The original count below uses rationals.
    The final real-entropy corollary uses the standard real numbers.

    Chapter twenty-one's argument, with the coherence a machine still needs
    measured just after a tick's noise.  The quantum facts enter as
    hypotheses, as they do on the page:

      a tick that finds coherence C leaves C' <= q2 * C     (q2 = (1 - 2p)^2)
      the uncertainty rises by C - C' on that tick
      a machine that can still hand its half back has E <= C'
      the uncertainty never passes M                        (the room)

      after_the_tick_chain        (1 - q2) E <= q2 (C - C'), for 0 <= q2 <= 1
      the_ticks_run_out_sooner    (1 - q2) T E <= q2 (M - S0)
      in_terms_of_the_chance      4p(1-p) T E <= (1-2p)^2 (M - S0), 0 <= p <= 1;
                                  at p = 1/2 the right side is 0
      a_thousand_bits             with n + 1 = 1001 and p = 1/100, T E < 24277 *)
From Coq Require Import QArith Lqa Lia.
Local Open Scope Q_scope.

Lemma after_the_tick_chain : forall C C' E q2 : Q,
  0 <= q2 -> q2 <= 1 -> C' <= q2 * C -> E <= C' ->
  (1 - q2) * E <= q2 * (C - C').
Proof.
  intros C C' E q2 Hq Hq1 Hc He.
  assert (H1 : E * (1 - q2) <= C' * (1 - q2)).
  { apply Qmult_le_compat_r; lra. }
  lra.
Qed.

Fixpoint ticks (t : nat) : Q := match t with O => 0 | S t' => ticks t' + 1 end.

Section Count.
  Variables Ent C C' : nat -> Q.     (* uncertainty before tick t; coherence found; coherence left *)
  Variables (T : nat) (E M q2 : Q).
  Hypothesis q2_low : 0 <= q2.
  Hypothesis q2_high : q2 <= 1.
  Hypothesis tick_raises : forall t, (t < T)%nat -> Ent t + (C t - C' t) <= Ent (S t).
  Hypothesis tick_keeps_at_most : forall t, (t < T)%nat -> C' t <= q2 * C t.
  Hypothesis still_decodable : forall t, (t < T)%nat -> E <= C' t.
  Hypothesis room : Ent T <= M.

  Lemma so_far : forall t, (t <= T)%nat -> (1 - q2) * (ticks t * E) <= q2 * (Ent t - Ent O).
  Proof.
    induction t as [|t IH]; intro Ht.
    - simpl. lra.
    - assert (Hlt : (t < T)%nat) by lia.
      specialize (IH (Nat.lt_le_incl _ _ Hlt)).
      pose proof (after_the_tick_chain (C t) (C' t) E q2 q2_low q2_high
                    (tick_keeps_at_most t Hlt) (still_decodable t Hlt)) as Hc.
      pose proof (tick_raises t Hlt) as Hr.
      assert (Hq : q2 * (Ent t + (C t - C' t)) <= q2 * Ent (S t)).
      { rewrite (Qmult_comm q2 (Ent t + (C t - C' t))), (Qmult_comm q2 (Ent (S t))).
        apply Qmult_le_compat_r; [exact Hr | exact q2_low]. }
      simpl ticks. lra.
  Qed.

  Theorem the_ticks_run_out_sooner : (1 - q2) * (ticks T * E) <= q2 * (M - Ent O).
  Proof.
    pose proof (so_far T (le_n T)) as H.
    assert (Hq : q2 * Ent T <= q2 * M).
    { rewrite (Qmult_comm q2 (Ent T)), (Qmult_comm q2 M).
      apply Qmult_le_compat_r; [exact room | exact q2_low]. }
    lra.
  Qed.
End Count.

(* 1 - (1 - 2p)^2 = 4p(1 - p), and (1 - 2p)^2 lies between 0 and 1 for a chance p. *)
Lemma share : forall p : Q, 1 - (1 - 2 * p) * (1 - 2 * p) == 4 * p * (1 - p).
Proof. intro p. ring. Qed.

Lemma kept_share_is_a_share : forall p : Q, 0 <= p -> p <= 1 ->
  0 <= (1 - 2 * p) * (1 - 2 * p) /\ (1 - 2 * p) * (1 - 2 * p) <= 1.
Proof.
  intros p H0 H1. split.
  - destruct (Qlt_le_dec (1 - 2 * p) 0) as [Hn|Hp].
    + assert (H : 0 <= (-(1 - 2 * p)) * (-(1 - 2 * p))) by (apply Qmult_le_0_compat; lra).
      assert (Hx : (-(1 - 2 * p)) * (-(1 - 2 * p)) == (1 - 2 * p) * (1 - 2 * p)) by ring.
      rewrite Hx in H. exact H.
    + apply Qmult_le_0_compat; exact Hp.
  - assert (H : 0 <= p * (1 - p)) by (apply Qmult_le_0_compat; lra).
    assert (Hx : (1 - 2 * p) * (1 - 2 * p) == 1 - 4 * (p * (1 - p))) by ring.
    rewrite Hx. lra.
Qed.

Theorem in_terms_of_the_chance :
  forall (Ent C C' : nat -> Q) (T : nat) (E M p : Q),
  0 <= p -> p <= 1 ->
  (forall t, (t < T)%nat -> Ent t + (C t - C' t) <= Ent (S t)) ->
  (forall t, (t < T)%nat -> C' t <= (1 - 2 * p) * (1 - 2 * p) * C t) ->
  (forall t, (t < T)%nat -> E <= C' t) ->
  Ent T <= M ->
  4 * p * (1 - p) * (ticks T * E) <= (1 - 2 * p) * (1 - 2 * p) * (M - Ent O).
Proof.
  intros Ent C C' T E M p H0 H1 Hr Hk Hd HM.
  destruct (kept_share_is_a_share p H0 H1) as [Hlo Hhi].
  pose proof (the_ticks_run_out_sooner Ent C C' T E M ((1 - 2 * p) * (1 - 2 * p)) Hlo Hhi Hr Hk Hd HM) as H.
  rewrite <- share. exact H.
Qed.

(* A thousand bits, each hit one tick in a hundred: 4p(1-p) = 396/10000, (1-2p)^2 = 9604/10000. *)
Example a_thousand_bits : forall x : Q,
  (396 # 10000) * x <= (9604 # 10000) * 1001 -> x < 24277.
Proof. intros x H. lra. Qed.

Print Assumptions after_the_tick_chain.
Print Assumptions the_ticks_run_out_sooner.
Print Assumptions in_terms_of_the_chance.
Print Assumptions a_thousand_bits.

From Coq Require Import Reals Lra Lia.
Local Open Scope R_scope.
Module RealBudget.
(** Here the tick entropies and the final measurement cost are real numbers.
    An intervening control may increase the entropy of the closed memory. *)
Theorem ticks_bound (S1 C C1:nat->R) T M ell p :
  0<=p<=1 ->
  (forall j, (j<T)%nat -> S1 j+C j-C1 j<=S1 (S j)) ->
  (forall j, (j<T)%nat -> C1 j<=(1-2*p)^2*C j) ->
  (forall j, (j<T)%nat -> ell<=C1 j) -> S1 T<=M ->
  4*p*(1-p)*INR T*ell<=(1-2*p)^2*(M-S1 O).
Proof.
 intros prob gain noise read cap;set (a:=(1-2*p)^2) in *.
 assert (range: 0<=a<=1).
 { unfold a;split; [apply pow2_ge_0|]. assert (0<=p*(1-p)) by (apply Rmult_le_pos;lra);nra. }
 assert (total:forall j, (j<=T)%nat ->
   (1-a)*INR j*ell <= a*(S1 j-S1 O)).
 { induction j;intro h.
   - simpl; nra.
   - assert (inrange:(j<T)%nat) by lia.
     specialize (IHj ltac:(lia)). specialize (gain j inrange).
     specialize (noise j inrange). specialize (read j inrange).
     pose proof (Rmult_le_compat_l (1-a) _ _ ltac:(lra) read).
     pose proof (Rmult_le_compat_l a _ _ (proj1 range) gain).
     rewrite S_INR; nra. }
 specialize (total T ltac:(lia)).
 pose proof (Rmult_le_compat_l a _ _ (proj1 range) cap).
 replace (4*p*(1-p)) with (1-a) by (unfold a;ring).
 nra.
Qed.
End RealBudget.
Print Assumptions RealBudget.ticks_bound.

Module ComparisonTime.
Section Window.
Variable value : nat -> R.

Fixpoint least_through (n : nat) : nat :=
  match n with
  | O => O
  | S j => if Rle_dec (value (S j)) (value (least_through j))
           then S j else least_through j
  end.

Lemma belongs n : (least_through n <= n)%nat.
Proof. induction n; cbn; [lia | destruct (Rle_dec _ _); lia]. Qed.

Lemma least n j : (j <= n)%nat -> value (least_through n) <= value j.
Proof.
  induction n as [|n ih]; intro h.
  - assert (j = O) by lia. subst. cbn. lra.
  - destruct (Nat.eq_dec j (S n)) as [-> | ne].
    + cbn. destruct (Rle_dec _ _); lra.
    + specialize (ih ltac:(lia)). cbn. destruct (Rle_dec _ _); lra.
Qed.
End Window.

(** Taking the least squared distance selects a comparison state at an
    actual tick. This also works when several ticks attain the minimum. *)
Theorem some_comparison {X : Type} (family : nat -> X) (distance : X -> R)
    (candidate : X -> Prop) (T : nat) a room :
  (0 < T)%nat ->
  (forall i, (i < T)%nat -> candidate (family i)) ->
  (forall ell, (forall i, (i < T)%nat -> ell <= (distance (family i))^2 / 2) ->
               a * INR T * ell <= room) ->
  exists i, (i < T)%nat /\ candidate (family i) /\
            a * INR T * (distance (family i))^2 <= 2 * room.
Proof.
  destruct T as [|m]; [lia |]. intros _ works budget.
  pose (v := fun j => distance (family j)^2 / 2).
  set (t := least_through v m).
  assert (bound : (t < S m)%nat) by (unfold t; pose proof (belongs v m); lia).
  exists t. split; [assumption | split; [apply works; assumption |]].
  specialize (budget (v t) ltac:(intros i hi; apply (least v m i); lia)).
  unfold v in budget. nra.
Qed.
End ComparisonTime.
Print Assumptions ComparisonTime.some_comparison.
