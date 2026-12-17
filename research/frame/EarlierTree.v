(* SCOPE NOTE: standalone proof scope. This arithmetic implication starts with a
   published recurrence. The legality of moves and the supply of places
   are separate questions under TreeStocks and TreeTimes. *)
(* Theorem 17, Komarath--Sarma--Sawlani, April 2016, p. 10.
   H counts vertices along a branch. t H counts configurations.
   Enlarge the bracket to all smaller heights. C covers any finite
   initial segment and rounding. The hypothesis concerns a recurrence,
   not the existence or legality of a pebbling strategy. *)
From Coq Require Import Arith Lia Ring.

Module EarlierTree.
Fixpoint prior (t : nat -> nat) (H : nat) :=
  match H with 0 => 0 | S n => prior t n + t n end.

Definition tail (H : nat) := (2*H+1)^(3*Nat.log2_up H).
Definition recurrence (t : nat -> nat) (C : nat) :=
  forall H, t H <= 2 * prior t H + (C + tail H).

(* The source bracket starts at an integer cut. Its location does not
   matter. A bounded initial segment can always be absorbed into C. *)
Theorem from_interval (t cut : nat -> nat) first
  (step : forall H, first <= H ->
    t H <= 2 * (prior t H - prior t (cut H)) + tail H) :
    recurrence t (prior t first).
Proof.
  intro H. destruct (le_dec first H) as [h|h].
  - specialize (step H h). lia.
  - assert (p : forall j, H < j -> t H <= prior t j).
    { induction j as [|j ih]; intro large; [lia|].
      cbn [prior]. destruct (Nat.eq_dec j H) as [->|diff]; [lia|].
      specialize (ih ltac:(lia)). lia. }
    specialize (p first ltac:(lia)). lia.
Qed.

Theorem sum_bound t C (rule : recurrence t C) H :
    t H <= 3^H * (C + tail H).
Proof.
  set (B := C + tail H).
  assert (bound : forall i, i <= H -> 2 * prior t i + B <= 3^i * B).
  { intros i. induction i as [|i ih]; intro le.
    - cbn [prior Nat.pow]. lia.
    - specialize (ih ltac:(lia)).
      assert (p : tail i <= tail H).
      { unfold tail. apply Nat.pow_le_mono; try lia.
        pose proof (Nat.log2_up_le_mono i H ltac:(lia)). lia. }
      specialize (rule i).
      cbn [prior]. rewrite Nat.pow_succ_r by lia.
      unfold B in *. nia. }
  exact (Nat.le_trans _ _ _ (rule H) (bound H (Nat.le_refl _))).
Qed.

Lemma tail_bits H C : C + tail H <= 2^(C + (Nat.log2_up H + 2)*(3*Nat.log2_up H)).
Proof.
  set (L := Nat.log2_up H).
  assert (p : H <= 2^L).
  { destruct H; [lia|]. apply Nat.log2_up_le_pow2; [lia|auto]. }
  assert (r : tail H <= 2^((L+2)*(3*L))).
  { rewrite Nat.pow_mul_r, Nat.pow_add_r. unfold tail.
    apply Nat.pow_le_mono_l. simpl (2^2). pose proof (Nat.pow_gt_lin_r 2 L ltac:(lia)). nia. }
  rewrite Nat.pow_add_r.
  pose proof (Nat.pow_gt_lin_r 2 C ltac:(lia)).
  pose proof (Nat.pow_gt_lin_r 2 ((L+2)*(3*L)) ltac:(lia)).
  nia.
Qed.

Lemma cube m : 10 <= m -> m^3 <= 2^m.
Proof.
  intro h. induction h.
  - vm_compute. repeat constructor.
  - rewrite (Nat.pow_succ_r 2 m) by lia.
    replace (S m) with (m+1) by lia.
    eapply Nat.le_trans; [| apply Nat.mul_le_mono_l; exact IHh].
    assert (expand : (m+1)^3 = m^3 + 3*m^2 + 3*m + 1) by (cbn [Nat.pow]; ring).
    rewrite expand.
    rewrite (Nat.pow_succ_r m 2) by lia.
    pose proof (Nat.mul_le_mono_r _ _ (m^2) h).
    assert (m <= m^2) by (cbn [Nat.pow]; nia). lia.
Qed.

Lemma cheap C d : exists start, forall H, start <= H ->
    (C + tail H)^d <= 2^H.
Proof.
  set (n := 10 + d*(C+24)).
  exists (S (2^n)). intros H big.
  set (L := Nat.log2_up H).
  set (m := L-1).
  assert (l : n < L).
  { unfold L. rewrite <- Nat.nle_gt. intro h.
    apply (Nat.log2_up_le_pow2 H n ltac:(lia)) in h. lia. }
  assert (small : 2^m < H).
  { unfold m. rewrite Nat.lt_nge. intro h.
    apply (Nat.log2_up_le_pow2 H (L-1) ltac:(lia)) in h.
    fold L in h. lia. }
  eapply Nat.le_trans.
  - apply Nat.pow_le_mono_l. apply tail_bits.
  - rewrite <- Nat.pow_mul_r. apply Nat.pow_le_mono_r; [lia|].
    fold L. unfold n in l.
    assert (r : C + (L+2)*(3*L) <= (C+24)*m^2).
    { assert (L = m+1) by (unfold m;lia).
      assert (10 <= m) by lia.
      rewrite (Nat.mul_add_distr_r C 24).
      apply Nat.add_le_mono.
      - rewrite <- (Nat.mul_1_r C) at 1. apply Nat.mul_le_mono_l.
        cbn [Nat.pow]. nia.
      - replace (24*m^2) with ((4*m)*(6*m)) by (cbn [Nat.pow]; ring).
        apply Nat.mul_le_mono; lia. }
    pose proof (Nat.mul_le_mono_r _ _ d r) as paid.
    assert (fits : d*(C+24) <= m) by (unfold m; lia).
    pose proof (Nat.mul_le_mono_r _ _ (m^2) fits).
    pose proof (cube m ltac:(lia)) as bound.
    rewrite (Nat.pow_succ_r m 2) in bound by lia. nia.
Qed.

Theorem exponent t C (rule : recurrence t C) d :
    exists start, forall H, start <= H -> (t H)^d <= (3^d * 2)^H.
Proof.
  destruct (cheap C d) as (n & hn).
  exists n. intros H h.
  eapply Nat.le_trans.
  - apply Nat.pow_le_mono_l. exact (sum_bound t C rule H).
  - rewrite !Nat.pow_mul_l, <- !Nat.pow_mul_r, (Nat.mul_comm H d).
    apply Nat.mul_le_mono_l. auto.
Qed.

Theorem quadratic t C (rule : recurrence t C) :
    exists start, forall H, start <= H -> t H <= 4*(2^H-1)^2.
Proof.
  destruct (exponent t C rule 4) as (n & hn).
  exists (S n). intros H h.
  assert (b : t H <= 4^H).
  { apply Nat.pow_le_mono_l_iff with (c:=4); [lia|].
    eapply Nat.le_trans; [apply hn; lia|].
    rewrite <- Nat.pow_mul_r, (Nat.mul_comm H 4), Nat.pow_mul_r.
    apply Nat.pow_le_mono_l. cbn. lia. }
  replace 4 with (2^2) in b by reflexivity.
  rewrite <- Nat.pow_mul_r, (Nat.mul_comm 2 H), Nat.pow_mul_r in b.
  pose proof (Nat.pow_gt_lin_r 2 H ltac:(lia)). cbn [Nat.pow] in b |- *. nia.
Qed.
End EarlierTree.
Print Assumptions EarlierTree.from_interval.
Print Assumptions EarlierTree.sum_bound.
Print Assumptions EarlierTree.exponent.
Print Assumptions EarlierTree.quadratic.
