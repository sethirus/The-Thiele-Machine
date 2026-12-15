(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Chapter twenty-one: counting what is still possible, in a world where
    nothing is ever lost.
    Coq 8.18, standard library only.  The counting part uses no axioms; the
    part that ends in a logarithm uses only the standard real-number axioms
    (Print Assumptions at the end).

    A part is described by two counts (n, a): it has n states and a of them
    are still possible, 1 <= a <= n.  Three steps are free:
      a reshuffle             (n, a)     to (n, a)
      bringing in something
      nobody knows about      (n, a)     to (n z, a z)
      no longer looking at
      a part of size z        (n z, c)   to (n, b),   b <= c <= b z, 1 <= b <= n
    The sizes allowed on the last line are exactly the ones a set of c pairs
    with b different first halves can have (the_pairs_fit_under_their_shadow).

      free_steps_never_shrink_the_share   along free steps a / n never falls
      settling_takes_settled_bits   from (n 2^k, a), the part beside k settled
                                    bits, to (n, a') needs a <= 2^k a'
      any_settling_takes_a_whole_bit      if a' < a then k >= 1
      and_that_many_are_enough            if a <= 2^k a' the free steps exist
      monotone_additive_is_log      a function on whole numbers that adds over
                                    products and never goes down is a constant
                                    times the logarithm
      a_reading_by_the_counts_is_the_log
                                    a reading s(n, a) that no free step raises
                                    and that adds over parts side by side is
                                    s(2, 1) times log2(n / a) *)
From Coq Require Import Arith Lia List Reals Lra ZArith.
Import ListNotations.

(* ---------- a set of pairs is no bigger than its first halves times the seconds ---------- *)
Section Shadow.
Variables X Z : Type.
Hypothesis decX : forall x y : X, {x = y} + {x <> y}.

Lemma the_pairs_fit_under_their_shadow : forall (C : list (X * Z)) (Zs : list Z),
  NoDup C -> (forall p, In p C -> In (snd p) Zs) ->
  length C <= length (nodup decX (map fst C)) * length Zs.
Proof.
  intros C Zs HC HZ.
  rewrite <- (prod_length (nodup decX (map fst C)) Zs).
  apply NoDup_incl_length; [exact HC|].
  intros [x z] Hin. apply in_prod.
  - apply nodup_In. change x with (fst (x, z)). apply in_map. exact Hin.
  - exact (HZ (x, z) Hin).
Qed.
End Shadow.

(* ---------- free steps on the two counts ---------- *)
Inductive free : nat * nat -> nat * nat -> Prop :=
| f_reshuffle : forall n a, free (n, a) (n, a)
| f_bring_in  : forall n a z, 1 <= z -> free (n, a) (n * z, a * z)
| f_stop_looking : forall n z c b, 1 <= n -> 1 <= z -> 1 <= b -> b <= n -> b <= c -> c <= b * z ->
               free (n * z, c) (n, b).

Inductive run : nat * nat -> nat * nat -> Prop :=
| r_nil  : forall s, run s s
| r_cons : forall s t u, free s t -> run t u -> run s u.

Lemma free_keeps_a_state : forall s t, free s t -> 1 <= fst s -> 1 <= fst t.
Proof. intros s t H; destruct H; simpl; nia. Qed.

Lemma free_never_shrinks_the_share : forall n a n' a', free (n, a) (n', a') -> a * n' <= a' * n.
Proof. intros n a n' a' H. inversion H; subst; nia. Qed.

Lemma free_steps_never_shrink_the_share : forall n a n' a',
  run (n, a) (n', a') -> 1 <= n -> a * n' <= a' * n.
Proof.
  intros n a n' a' H. remember (n, a) as s. remember (n', a') as u.
  revert n a n' a' Heqs Hequ.
  induction H as [s|s [m b] u Hf Hr IH]; intros n a n' a' Hs Hu Hn.
  - subst. injection Hu; intros; subst. lia.
  - subst. pose proof (free_never_shrinks_the_share _ _ _ _ Hf) as H1.
    assert (Hm : 1 <= m) by (apply (free_keeps_a_state _ _ Hf); simpl; lia).
    specialize (IH m b n' a' eq_refl eq_refl Hm).
    assert (a * n' * m <= a' * n * m) by nia.
    apply (Nat.mul_le_mono_pos_r _ _ m); lia.
Qed.

Theorem settling_takes_settled_bits : forall n a a' k, 1 <= n ->
  run (n * 2 ^ k, a) (n, a') -> a <= 2 ^ k * a'.
Proof.
  intros n a a' k Hn H.
  assert (Hp : 1 <= 2 ^ k) by (pose proof (Nat.pow_nonzero 2 k); lia).
  pose proof (free_steps_never_shrink_the_share _ _ _ _ H ltac:(nia)) as M.
  apply (Nat.mul_le_mono_pos_r _ _ n); nia.
Qed.

Corollary any_settling_takes_a_whole_bit : forall n a a' k, 1 <= n -> a' < a ->
  run (n * 2 ^ k, a) (n, a') -> 1 <= k.
Proof.
  intros n a a' k Hn Hlt H. pose proof (settling_takes_settled_bits n a a' k Hn H) as F.
  destruct k; [simpl in F; lia | lia].
Qed.

Theorem and_that_many_are_enough : forall n a a' k,
  1 <= n -> 1 <= a' -> a' <= a -> a' <= n -> a <= 2 ^ k * a' ->
  run (n * 2 ^ k, a) (n, a').
Proof.
  intros n a a' k Hn H1 H2 H3 Ha.
  assert (Hp : 1 <= 2 ^ k) by (pose proof (Nat.pow_nonzero 2 k); lia).
  eapply r_cons; [apply f_stop_looking; [exact Hn | exact Hp | exact H1 | exact H3 | exact H2 | rewrite Nat.mul_comm; exact Ha] | apply r_nil].
Qed.

Theorem five_to_two n k : 5 <= n ->
    (run (n * 2 ^ k, 5) (n, 2) <-> 2 <= k).
Proof.
  intro hn. split.
  - intro play. pose proof (settling_takes_settled_bits n 5 2 k ltac:(lia) play).
    destruct k as [|[|k]]; simpl in *; lia.
  - intro hk. apply and_that_many_are_enough; try lia.
    assert (h : 2^2 <= 2^k) by (apply Nat.pow_le_mono_r; lia). change (4 <= 2^k) in h. lia.
Qed.
Print Assumptions five_to_two.
Print Assumptions settling_takes_settled_bits.
Print Assumptions any_settling_takes_a_whole_bit.
Print Assumptions and_that_many_are_enough.
Print Assumptions the_pairs_fit_under_their_shadow.

(* ---------- adds over products and never goes down: a logarithm ---------- *)
Local Open Scope R_scope.

Lemma nat_unbounded : forall r : R, exists n : nat, r < INR n.
Proof.
  intro r. destruct (archimed r) as [H _].
  exists (Z.abs_nat (up r)).
  rewrite INR_IZR_INZ, Zabs2Nat.id_abs.
  assert (L : (up r <= Z.abs (up r))%Z) by lia.
  apply IZR_le in L. lra.
Qed.

Lemma ln_le' : forall x y, 0 < x -> x <= y -> ln x <= ln y.
Proof.
  intros x y Hx Hxy. destruct (Rle_lt_or_eq_dec x y Hxy) as [h|h].
  - left. apply ln_increasing; auto.
  - right. subst. reflexivity.
Qed.

Lemma pow_ge1 : forall a k, (1 <= a)%nat -> (1 <= a ^ k)%nat.
Proof. intros a k Ha. induction k; simpl; nia. Qed.

Section MonotoneLog.
Variable F : nat -> R.
Hypothesis Fmul : forall a b, (1 <= a)%nat -> (1 <= b)%nat -> F (a * b)%nat = F a + F b.
Hypothesis Fmono : forall a b, (1 <= a)%nat -> (a <= b)%nat -> F a <= F b.

Lemma F1 : F 1%nat = 0.
Proof. pose proof (Fmul 1 1 (le_n 1) (le_n 1)) as H. simpl in H. lra. Qed.

Lemma Fpow : forall a k, (1 <= a)%nat -> F (a ^ k)%nat = INR k * F a.
Proof.
  intros a k Ha. induction k as [|k IH].
  - simpl. rewrite F1. ring.
  - change (a ^ S k)%nat with (a * a ^ k)%nat.
    rewrite Fmul by (auto using pow_ge1). rewrite IH, S_INR. ring.
Qed.

Theorem monotone_additive_is_log : forall n, (1 <= n)%nat -> F n * ln 2 = F 2%nat * ln (INR n).
Proof.
  intros n Hn.
  assert (Hl2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HF2 : 0 <= F 2%nat) by (rewrite <- F1; apply Fmono; lia).
  assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Htwo : INR 2 = 2) by (simpl; lra).
  set (D := F n * ln 2 - F 2%nat * ln (INR n)).
  assert (Hbound : forall k, (1 <= k)%nat -> INR k * Rabs D <= F 2%nat * ln 2).
  { intros k Hk.
    set (N := (n ^ k)%nat).
    assert (HN : (0 < N)%nat) by (unfold N; pose proof (pow_ge1 n k Hn); lia).
    destruct (Nat.log2_spec N HN) as [Hlo Hhi].
    set (j := Nat.log2 N) in *.
    assert (Hhi' : (N <= 2 ^ S j)%nat) by lia.
    assert (A1 : INR j * F 2%nat <= INR k * F n).
    { rewrite <- (Fpow 2 j) by lia. rewrite <- (Fpow n k) by lia. apply Fmono; [apply pow_ge1; lia | exact Hlo]. }
    assert (A2 : INR k * F n <= INR (S j) * F 2%nat).
    { rewrite <- (Fpow 2 (S j)) by lia. rewrite <- (Fpow n k) by lia. apply Fmono; [lia | exact Hhi']. }
    assert (B1 : INR j * ln 2 <= INR k * ln (INR n)).
    { rewrite <- !ln_pow by lra. apply ln_le'; [apply pow_lt; lra|].
      rewrite <- Htwo, <- !pow_INR. apply le_INR. exact Hlo. }
    assert (B2 : INR k * ln (INR n) <= INR (S j) * ln 2).
    { rewrite <- !ln_pow by lra. apply ln_le'; [apply pow_lt; lra|].
      rewrite <- Htwo, <- !pow_INR. apply le_INR. exact Hhi'. }
    rewrite S_INR in A2, B2.
    pose proof (Rmult_le_compat_r (ln 2) _ _ (Rlt_le _ _ Hl2) A1) as P1.
    pose proof (Rmult_le_compat_r (ln 2) _ _ (Rlt_le _ _ Hl2) A2) as P2.
    pose proof (Rmult_le_compat_r (F 2%nat) _ _ HF2 B1) as P3.
    pose proof (Rmult_le_compat_r (F 2%nat) _ _ HF2 B2) as P4.
    assert (Hk0 : 0 <= INR k) by apply pos_INR.
    unfold D. destruct (Rcase_abs (F n * ln 2 - F 2%nat * ln (INR n))) as [h|h].
    - rewrite Rabs_left by exact h. nra.
    - rewrite Rabs_right by exact h. nra. }
  destruct (Req_dec D 0) as [H0|Hne]; [unfold D in H0; lra|].
  exfalso.
  assert (Hpos : 0 < Rabs D) by (apply Rabs_pos_lt; exact Hne).
  destruct (nat_unbounded (F 2%nat * ln 2 / Rabs D)) as [k Hk].
  pose proof (Hbound (S k) ltac:(lia)) as Hb. rewrite S_INR in Hb.
  assert (Hlt : F 2%nat * ln 2 < INR k * Rabs D).
  { apply (Rmult_lt_reg_r (/ Rabs D)); [apply Rinv_0_lt_compat; exact Hpos|].
    replace (INR k * Rabs D * / Rabs D) with (INR k) by (field; lra).
    unfold Rdiv in Hk. lra. }
  nra.
Qed.
End MonotoneLog.

(* ---------- a reading that goes by the two counts alone ---------- *)
Section ReadingByTheCounts.
(* s n a: how settled a part with n states reads when a of them are still possible. *)
Variable s : nat -> nat -> R.
(* no free step raises it *)
Hypothesis no_free_step_raises_it : forall n a n' a',
  (1 <= a)%nat -> (a <= n)%nat -> run (n, a) (n', a') -> s n' a' <= s n a.
(* two parts side by side read as the sum *)
Hypothesis side_by_side_adds : forall n a m b,
  (1 <= a)%nat -> (a <= n)%nat -> (1 <= b)%nat -> (b <= m)%nat ->
  s (n * m) (a * b) = s n a + s m b.

Lemma the_share_is_all_it_reads : forall n a z,
  (1 <= a)%nat -> (a <= n)%nat -> (1 <= z)%nat -> s (n * z) (a * z) = s n a.
Proof.
  intros n a z Ha Hn Hz. apply Rle_antisym.
  - apply no_free_step_raises_it; [exact Ha | exact Hn |].
    eapply r_cons; [apply f_bring_in; exact Hz | apply r_nil].
  - apply no_free_step_raises_it; [nia | nia |].
    eapply r_cons; [apply f_stop_looking; [lia | exact Hz | exact Ha | exact Hn | | apply Nat.le_refl] | apply r_nil].
    rewrite <- (Nat.mul_1_r a) at 1. apply Nat.mul_le_mono_l. exact Hz.
Qed.

Let G (n : nat) : R := s n 1.

Lemma G_adds : forall a b, (1 <= a)%nat -> (1 <= b)%nat -> G (a * b) = G a + G b.
Proof.
  intros a b Ha Hb. unfold G.
  pose proof (side_by_side_adds a 1 b 1 (le_n 1) Ha (le_n 1) Hb) as H.
  simpl in H. exact H.
Qed.

Lemma G_never_goes_down : forall a b, (1 <= a)%nat -> (a <= b)%nat -> G a <= G b.
Proof.
  intros a b Ha Hab. unfold G.
  apply no_free_step_raises_it; [lia | lia |].
  eapply r_cons; [apply (f_bring_in b 1 a); exact Ha |].
  rewrite Nat.mul_comm, Nat.mul_1_l.
  eapply r_cons; [apply (f_stop_looking a b a 1); lia | apply r_nil].
Qed.

Theorem a_reading_by_the_counts_is_the_log : forall n a,
  (1 <= a)%nat -> (a <= n)%nat ->
  s n a * ln 2 = s 2 1 * (ln (INR n) - ln (INR a)).
Proof.
  intros n a Ha Hn.
  pose proof (monotone_additive_is_log G G_adds G_never_goes_down) as L.
  assert (Hsplit : G n = s n a + G a).
  { unfold G.
    pose proof (side_by_side_adds n a a 1 Ha Hn (le_n 1) Ha) as H1.
    pose proof (the_share_is_all_it_reads n 1 a (le_n 1) ltac:(lia) Ha) as H2.
    rewrite Nat.mul_1_r in H1. rewrite Nat.mul_1_l in H2. lra. }
  pose proof (L n ltac:(lia)) as Ln. pose proof (L a Ha) as La.
  unfold G in Ln, La, Hsplit. fold (G 2%nat) in *.
  unfold G in *. nra.
Qed.
End ReadingByTheCounts.

Print Assumptions monotone_additive_is_log.
Print Assumptions a_reading_by_the_counts_is_the_log.
