(* SCOPE NOTE: standalone proof scope. For Claim T25b the clock of the
   specified minimum-room clean tree walk is defined here by the page's own
   clock rules: the climb rule s(1) = 1, s(m) = 2 s(a) + s(m - a) with a the
   largest power of two below m, and the tree rule t(h) = 3 t(h-1) + s(m) -
   s(m-1) at an ordinary height, t(h) = 4 t(h-1) + 1 one height above each
   room threshold 0, 1, 5, 133, ...  That the move-by-move walk follows these
   rules at every height is proved in ch22_tree_walk.v, not here, and nothing
   here says the walk is the fastest. *)
(* Chapter twenty-two: how the clock of the clean tree walk grows.

   The climb.  [climb m] follows the climb rule word for word.  It never falls
   as m grows (so the extra ticks of an ordinary height are an honest
   difference), it is at most 3^q when m <= 2^q, and at most 4 m^2.

   The walk.  [shape h] is the pair (edge length, number of foot changes so
   far) at height h; [threshold d] is the d-th room threshold, the heights
   0, 1, 5, 133, 2^136 + 133, ...  The foot changes on the step out of a
   threshold height.  [clock h] is t(h).

     clock_through_sixteen             the first seventeen clock readings
     foot_changes_below_134            below 134 the foot changes on the steps
                                       out of 0, 1, 5 and 133 and nowhere else
     clock_below_329_through_133       100 t(h) < 329 3^h for h <= 133
     clock_jumps_at_134                t(134) = 4 t(133) + 1 and
                                       329 3^134 < 100 t(134)
     clock_sandwich                    P(h) <= t(h) and t(h) + a(h) <= 7 P(h),
                                       P(h) = 3^(h-J) 4^J, J foot changes so far
     clock_between_powers              3^h <= t(h) <= 112 h^2 3^h for h >= 1
     clock_ratio_unbounded             for every C, from some height on
                                       C 3^h < t(h)
     clock_exponent_above              2^p > 3^q: from some height on
                                       t(h)^q < (N+1)^p, N + 1 = 2^(h+1)
     clock_exponent_below              2^p < 3^q: from some height on
                                       (N+1)^p < t(h)^q

   Since 2^p and 3^q differ whenever q >= 1, the last two together say that
   log t(h) / log (N+1) tends to log_2 3: every fraction p/q above log_2 3 is
   eventually above the ratio, and every fraction below is eventually below.
   That reading of the two integer statements as a limit of real logarithms
   is argued here, not proved. *)

From Coq Require Import Arith Lia NArith ZArith List.
Import ListNotations.

Module TreeClockGrowth.

(* ------------------------------------------------------------------ *)
(* Exponential beats polynomial, in whole numbers.                     *)
(* ------------------------------------------------------------------ *)

Lemma bernoulli a n : a ^ n * (a + n) <= a * (a + 1) ^ n.
Proof.
  induction n as [|n IH]; [simpl; lia|].
  rewrite !Nat.pow_succ_r'.
  pose proof (Nat.mul_le_mono_r _ _ (a + 1) IH). nia.
Qed.

Lemma linear_gap a b n : a < b -> n * a ^ n <= a * b ^ n.
Proof.
  intros H. pose proof (bernoulli a n) as B.
  assert ((a + 1) ^ n <= b ^ n) by (apply Nat.pow_le_mono_l; lia).
  nia.
Qed.

Lemma poly_exp a b c k : a < b ->
  exists H, forall h, H <= h -> c * h ^ k * a ^ h < b ^ h.
Proof.
  intros Hab. destruct a as [|a'].
  - exists 1. intros h Hh. rewrite Nat.pow_0_l by lia.
    pose proof (Nat.pow_nonzero b h ltac:(lia)). lia.
  - set (a := S a') in *. set (r := S k).
    set (K := a ^ r * c * (2 * r) ^ k + 1).
    exists (r * K). intros h Hh.
    set (n := h / r). set (s := h mod r).
    assert (Hd : h = r * n + s) by (apply Nat.div_mod; lia).
    assert (Hs : s < r) by (apply Nat.mod_upper_bound; lia).
    assert (Hn : K <= n) by (apply Nat.div_le_lower_bound; lia).
    assert (Hn1 : 1 <= n) by lia.
    (* n^r a^h <= a^r b^h *)
    assert (G : n * a ^ n <= a * b ^ n) by (apply linear_gap; lia).
    assert (G2 : (n * a ^ n) ^ r <= (a * b ^ n) ^ r) by (apply Nat.pow_le_mono_l; exact G).
    rewrite !Nat.pow_mul_l, <- !Nat.pow_mul_r in G2.
    assert (G3 : a ^ s <= b ^ s) by (apply Nat.pow_le_mono_l; lia).
    assert (G4 : n ^ r * a ^ h <= a ^ r * b ^ h).
    { rewrite Hd, !Nat.pow_add_r, (Nat.mul_comm r n).
      pose proof (Nat.mul_le_mono _ _ _ _ G2 G3). nia. }
    (* a^r c h^k < n^r *)
    assert (Hh2 : h <= 2 * r * n) by nia.
    assert (P1 : h ^ k <= (2 * r) ^ k * n ^ k).
    { rewrite <- Nat.pow_mul_l. apply Nat.pow_le_mono_l. lia. }
    assert (P2 : 1 <= n ^ k) by (pose proof (Nat.pow_nonzero n k ltac:(lia)); lia).
    assert (P3 : a ^ r * c * h ^ k < n ^ r).
    { unfold r at 2. rewrite Nat.pow_succ_r'.
      apply Nat.le_lt_trans with (a ^ r * c * ((2 * r) ^ k * n ^ k)).
      - apply Nat.mul_le_mono_l. exact P1.
      - unfold K in Hn. nia. }
    assert (Ah : 0 < a ^ h) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    assert (Ar : 0 < a ^ r) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    apply (Nat.mul_lt_mono_pos_l (a ^ r)); [exact Ar|].
    apply Nat.lt_le_trans with (n ^ r * a ^ h); [|exact G4].
    replace (a ^ r * (c * h ^ k * a ^ h)) with ((a ^ r * c * h ^ k) * a ^ h) by ring.
    apply Nat.mul_lt_mono_pos_r; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The climb rule.                                                     *)
(* ------------------------------------------------------------------ *)

Fixpoint climb_fuel (fuel m : nat) : nat :=
  match fuel with
  | 0 => 1
  | S f =>
      if m <=? 1 then 1
      else 2 * climb_fuel f (2 ^ Nat.log2 (m - 1))
           + climb_fuel f (m - 2 ^ Nat.log2 (m - 1))
  end.

Definition climb (m : nat) : nat := climb_fuel m m.

(* For m >= 2 the split point is the largest power of two strictly below m. *)
Lemma split_point m : 2 <= m ->
  1 <= 2 ^ Nat.log2 (m - 1) < m /\ m <= 2 * 2 ^ Nat.log2 (m - 1).
Proof.
  intros H. destruct (Nat.log2_spec (m - 1) ltac:(lia)) as [L U].
  rewrite Nat.pow_succ_r' in U.
  pose proof (Nat.pow_nonzero 2 (Nat.log2 (m - 1)) ltac:(lia)). lia.
Qed.

Lemma climb_fuel_enough : forall f g m, m <= f -> m <= g ->
  climb_fuel f m = climb_fuel g m.
Proof.
  induction f as [|f IH]; intros g m Hf Hg.
  - assert (m = 0) by lia; subst. destruct g; reflexivity.
  - destruct g as [|g]; [assert (m = 0) by lia; subst; reflexivity|].
    cbn [climb_fuel]. destruct (m <=? 1) eqn:E; [reflexivity|].
    apply Nat.leb_gt in E. destruct (split_point m ltac:(lia)) as [[A B] _].
    rewrite (IH g (2 ^ Nat.log2 (m - 1))), (IH g (m - 2 ^ Nat.log2 (m - 1))) by lia.
    reflexivity.
Qed.

Lemma climb_small m : m <= 1 -> climb m = 1.
Proof. intros H. destruct m as [|[|m]]; [reflexivity|reflexivity|lia]. Qed.

Lemma climb_split m : 2 <= m ->
  climb m = 2 * climb (2 ^ Nat.log2 (m - 1)) + climb (m - 2 ^ Nat.log2 (m - 1)).
Proof.
  intros H. destruct (split_point m H) as [[A B] _].
  unfold climb at 1. destruct m as [|m']; [lia|].
  cbn [climb_fuel]. replace (S m' <=? 1) with false by (symmetry; apply Nat.leb_gt; lia).
  unfold climb. rewrite (climb_fuel_enough m' (2 ^ Nat.log2 (S m' - 1))),
    (climb_fuel_enough m' (S m' - 2 ^ Nat.log2 (S m' - 1))) by lia.
  reflexivity.
Qed.

(* Up to 2^q squares the climb costs at most 3^q ticks. *)
Lemma climb_pow : forall q m, m <= 2 ^ q -> climb m <= 3 ^ q.
Proof.
  induction q as [|q IH]; intros m Hm.
  - rewrite climb_small by (simpl in Hm; lia). simpl; lia.
  - destruct (le_lt_dec m (2 ^ q)) as [L|L].
    + specialize (IH m L). rewrite Nat.pow_succ_r'. lia.
    + pose proof (Nat.pow_nonzero 2 q ltac:(lia)).
      rewrite Nat.pow_succ_r' in Hm.
      assert (E : Nat.log2 (m - 1) = q) by (apply Nat.log2_unique; [lia|rewrite Nat.pow_succ_r'; lia]).
      rewrite climb_split by lia. rewrite E.
      pose proof (IH (2 ^ q) (le_n _)). pose proof (IH (m - 2 ^ q) ltac:(lia)).
      rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma climb_quadratic n : 1 <= n -> climb n <= 4 * n * n.
Proof.
  intros H. destruct (le_lt_dec n 1) as [L|L].
  - rewrite climb_small by lia. lia.
  - destruct (split_point n ltac:(lia)) as [[A B] C].
    set (q := S (Nat.log2 (n - 1))).
    assert (Q : 2 ^ q = 2 * 2 ^ Nat.log2 (n - 1)) by (unfold q; apply Nat.pow_succ_r').
    assert (Sq : climb n <= 3 ^ q) by (apply climb_pow; lia).
    assert (T : 3 ^ q <= 4 ^ q) by (apply Nat.pow_le_mono_l; lia).
    assert (F : 4 ^ q = 2 ^ q * 2 ^ q) by (rewrite <- Nat.pow_mul_l; reflexivity).
    nia.
Qed.

(* The climb never gets shorter as the edge grows. *)
Lemma climb_monotone : forall m, climb m <= climb (S m).
Proof.
  induction m as [m IH] using lt_wf_ind.
  destruct (le_lt_dec m 1) as [S1|S1].
  - destruct m as [|[|]]; [reflexivity|cbv; lia|lia].
  - rewrite (climb_split (S m)) by lia. rewrite (climb_split m) by lia.
    replace (S m - 1) with m by lia.
    destruct (Nat.log2_succ_or (m - 1)) as [E|E]; replace (S (m - 1)) with m in E by lia.
    + (* m is a power of two: the longer climb starts with the whole shorter one *)
      destruct (Nat.log2_eq_succ_is_pow2 (m - 1)) as [b Hb];
        [replace (S (m - 1)) with m by lia; exact E|].
      replace (S (m - 1)) with m in Hb by lia.
      assert (P : 2 ^ Nat.log2 m = m) by (rewrite Hb, Nat.log2_pow2; lia).
      rewrite P. rewrite <- (climb_split m) by lia. lia.
    + rewrite E. destruct (split_point m ltac:(lia)) as [[A B] _].
      replace (S m - 2 ^ Nat.log2 (m - 1)) with (S (m - 2 ^ Nat.log2 (m - 1))) by lia.
      pose proof (IH (m - 2 ^ Nat.log2 (m - 1)) ltac:(lia)). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The walk: thresholds, the edge, the foot changes and the clock.     *)
(* ------------------------------------------------------------------ *)

Fixpoint threshold (d : nat) : nat :=
  match d with 0 => 0 | S j => threshold j + 2 ^ (threshold j + j) end.

(* (edge length, foot changes so far) at each height *)
Fixpoint shape (h : nat) : nat * nat :=
  match h with
  | 0 => (0, 0)
  | S j => let (m, d) := shape j in
           if j =? threshold d then (1, S d) else (S m, d)
  end.

Definition edge h := fst (shape h).
Definition jumps h := snd (shape h).

(* The step from height h to h + 1 changes the foot. *)
Definition changes (h : nat) : bool := h =? threshold (jumps h).

Fixpoint clock (h : nat) : nat :=
  match h with
  | 0 => 1
  | S j => if changes j then 4 * clock j + 1
           else 3 * clock j + (climb (S (edge j)) - climb (edge j))
  end.

(* The same clock in binary, for computing. *)
Fixpoint clockN (h : nat) : N :=
  match h with
  | 0 => 1%N
  | S j => if changes j then (4 * clockN j + 1)%N
           else (3 * clockN j + N.of_nat (climb (S (edge j)) - climb (edge j)))%N
  end.

Lemma clockN_is_clock h : clockN h = N.of_nat (clock h).
Proof.
  induction h as [|h IH]; [reflexivity|]. cbn [clockN clock]. rewrite IH.
  destruct (changes h); rewrite ?Nat2N.inj_add, ?Nat2N.inj_mul; reflexivity.
Qed.

Lemma clock_S h : clock (S h) =
  if changes h then 4 * clock h + 1
  else 3 * clock h + (climb (S (edge h)) - climb (edge h)).
Proof. reflexivity. Qed.

Lemma shape_S h : shape (S h) =
  if changes h then (1, S (jumps h)) else (S (edge h), jumps h).
Proof. unfold changes, edge, jumps. simpl. destruct (shape h); reflexivity. Qed.

Lemma jumps_S h : jumps (S h) = if changes h then S (jumps h) else jumps h.
Proof. unfold jumps at 1. rewrite shape_S. destruct (changes h); reflexivity. Qed.

Lemma edge_S h : edge (S h) = if changes h then 1 else S (edge h).
Proof. unfold edge at 1. rewrite shape_S. destruct (changes h); reflexivity. Qed.

Lemma threshold_grows j : threshold j < threshold (S j).
Proof. simpl. pose proof (Nat.pow_nonzero 2 (threshold j + j) ltac:(lia)). lia. Qed.

Lemma threshold_mono i j : i < j -> threshold i < threshold j.
Proof.
  intros H. induction H as [|j H IH]; [apply threshold_grows|].
  pose proof (threshold_grows j). lia.
Qed.

Lemma threshold_ge j : j <= threshold j.
Proof. induction j as [|j IH]; [lia|]. pose proof (threshold_grows j). lia. Qed.

Lemma threshold_pow j : 2 ^ j <= threshold (S j).
Proof. simpl. pose proof (Nat.pow_le_mono_r 2 j (threshold j + j) ltac:(lia) ltac:(lia)). lia. Qed.

(* Above height zero the walk sits strictly above its last threshold and at
   or below its next one, and the edge is the distance from the last one. *)
Lemma walk_invariant h : 1 <= h ->
  1 <= jumps h /\ threshold (jumps h - 1) < h <= threshold (jumps h) /\
  edge h = h - threshold (jumps h - 1).
Proof.
  induction h as [|h IH]; intros H; [lia|].
  destruct (Nat.eq_dec h 0) as [->|Z]; [cbv; lia|].
  destruct (IH ltac:(lia)) as (J & [Lo Hi] & E).
  rewrite jumps_S, edge_S. unfold changes in *.
  destruct (h =? threshold (jumps h)) eqn:C.
  - apply Nat.eqb_eq in C. replace (S (jumps h) - 1) with (jumps h) by lia.
    pose proof (threshold_grows (jumps h)). lia.
  - apply Nat.eqb_neq in C. lia.
Qed.

Lemma jumps_le h : jumps h <= h.
Proof.
  destruct (Nat.eq_dec h 0) as [->|Z]; [reflexivity|].
  destruct (walk_invariant h ltac:(lia)) as (J & [Lo _] & _).
  pose proof (threshold_ge (jumps h - 1)). lia.
Qed.

Lemma edge_le h : edge h <= h.
Proof.
  destruct (Nat.eq_dec h 0) as [->|Z]; [reflexivity|].
  destruct (walk_invariant h ltac:(lia)) as (_ & _ & E). lia.
Qed.

(* Fewer than 2 + log_2 h changes: 2^J <= 4h. *)
Lemma jumps_log h : 1 <= h -> 2 ^ jumps h <= 4 * h.
Proof.
  intros H. destruct (walk_invariant h H) as (J & [Lo _] & _).
  destruct (jumps h) as [|[|i]] eqn:E; [lia|simpl; lia|].
  replace (S (S i) - 1) with (S i) in Lo by lia.
  pose proof (threshold_pow i). rewrite !Nat.pow_succ_r'. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The first heights, by computation.                                  *)
(* ------------------------------------------------------------------ *)

Theorem clock_through_sixteen :
  map clockN (seq 0 17) =
  [1; 5; 21; 65; 199; 599; 2397; 7193; 21583; 64751; 194263; 582791;
   1748377; 5245133; 15735427; 47206283; 141618853]%N.
Proof. vm_compute. reflexivity. Qed.

Theorem foot_changes_below_134 h : h < 134 ->
  (changes h = true <-> h = 0 \/ h = 1 \/ h = 5 \/ h = 133).
Proof.
  intros H.
  assert (All : forallb (fun h => Bool.eqb (changes h)
                   ((h =? 0) || (h =? 1) || (h =? 5) || (h =? 133))) (seq 0 134) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in All. specialize (All h ltac:(apply in_seq; lia)).
  apply Bool.eqb_prop in All. rewrite All, !Bool.orb_true_iff, !Nat.eqb_eq. tauto.
Qed.

Lemma threshold_three : threshold 3 = 133.
Proof. reflexivity. Qed.

Lemma shape_middle n : 6 + n <= 133 -> edge (6 + n) = 1 + n /\ jumps (6 + n) = 3.
Proof.
  induction n as [|n IH]; intros H; [split; reflexivity|].
  destruct (IH ltac:(lia)) as [E J].
  replace (6 + S n) with (S (6 + n)) by lia.
  assert (C : changes (6 + n) = false)
    by (unfold changes; rewrite J, threshold_three; apply Nat.eqb_neq; lia).
  rewrite edge_S, jumps_S, C. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Below 3.29 times 3^h through height 133, and above it at 134.       *)
(* ------------------------------------------------------------------ *)

(* From height sixteen on each extra is at most 3^7 = 2187, so the ratio
   rises by at most 2187 / (2 3^16) in all. *)
Lemma tail_bound n : 16 + n <= 133 ->
  2 * clock (16 + n) + 2187 <= 3 ^ n * (2 * clock 16 + 2187).
Proof.
  induction n as [|n IH]; intros H; [rewrite Nat.add_0_r; change (3 ^ 0) with 1; lia|].
  specialize (IH ltac:(lia)).
  destruct (shape_middle (10 + n) ltac:(lia)) as [E J].
  replace (6 + (10 + n)) with (16 + n) in E, J by lia.
  assert (C : changes (16 + n) = false)
    by (unfold changes; rewrite J, threshold_three; apply Nat.eqb_neq; lia).
  replace (16 + S n) with (S (16 + n)) by lia.
  rewrite clock_S, C, E.
  assert (X : climb (S (1 + (10 + n))) <= 3 ^ 7) by (apply climb_pow; simpl; lia).
  change (3 ^ 7) with 2187 in X. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma clock16 : Z.of_nat (clock 16) = 141618853%Z.
Proof.
  rewrite <- nat_N_Z, <- clockN_is_clock.
  assert (E : clockN 16 = 141618853%N) by (vm_compute; reflexivity).
  rewrite E. reflexivity.
Qed.

Theorem clock_below_329_through_133 h : h <= 133 -> 100 * clock h < 329 * 3 ^ h.
Proof.
  intros H. destruct (le_lt_dec h 16) as [L|L].
  - assert (All : forallb (fun h => (100 * clockN h <? 329 * 3 ^ N.of_nat h)%N) (seq 0 17) = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in All. specialize (All h ltac:(apply in_seq; lia)).
    apply N.ltb_lt in All.
    assert (P : N.of_nat (3 ^ h) = (3 ^ N.of_nat h)%N) by (rewrite Nat2N.inj_pow; reflexivity).
    rewrite clockN_is_clock, <- P in All. clear P. lia.
  - pose proof (tail_bound (h - 16) ltac:(lia)) as T.
    replace (16 + (h - 16)) with h in T by lia.
    assert (P : 3 ^ h = 3 ^ (h - 16) * 3 ^ 16) by (rewrite <- Nat.pow_add_r; f_equal; lia).
    apply Nat2Z.inj_le in T. apply Nat2Z.inj_lt. rewrite P.
    repeat rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul in T. rewrite clock16 in T.
    rewrite !Nat2Z.inj_mul.
    assert (P16 : Z.of_nat (3 ^ 16) = 43046721%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
    rewrite P16.
    pose proof (Nat2Z.is_nonneg (3 ^ (h - 16))). clear P P16. lia.
Qed.

Lemma clock_triples h : 3 * clock h <= clock (S h).
Proof. rewrite clock_S. destruct (changes h); lia. Qed.

Lemma clock_from n h : 3 ^ n * clock h <= clock (n + h).
Proof.
  induction n as [|n IH]; [simpl; lia|].
  pose proof (clock_triples (n + h)). rewrite Nat.pow_succ_r'.
  change (S n + h) with (S (n + h)). lia.
Qed.

Theorem clock_jumps_at_134 :
  clock 134 = 4 * clock 133 + 1 /\ 329 * 3 ^ 134 < 100 * clock 134.
Proof.
  assert (C : changes 133 = true) by (apply foot_changes_below_134; lia).
  assert (E : clock 134 = 4 * clock 133 + 1) by (rewrite (clock_S 133), C; reflexivity).
  split; [exact E|].
  pose proof (clock_from 127 6) as F. change (127 + 6) with 133 in F.
  assert (S6 : clock 6 = 2397) by reflexivity. rewrite S6 in F.
  change (3 ^ 134) with (3 ^ (127 + 7)). rewrite Nat.pow_add_r.
  change (3 ^ 7) with 2187.
  remember (3 ^ 127) as X eqn:EX. clear EX C. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The copy clock: three copies at an ordinary height, four at a change. *)
(* ------------------------------------------------------------------ *)

Definition copies h := 3 ^ (h - jumps h) * 4 ^ jumps h.
Definition allowance h := 2 * h * h + 6 * h + 6.

Lemma ordinary_extra h : changes h = false ->
  climb (S (edge h)) - climb (edge h) <= 4 * S h * S h.
Proof.
  intros _. pose proof (climb_quadratic (S (edge h)) ltac:(lia)).
  pose proof (edge_le h). nia.
Qed.

Theorem clock_sandwich h : copies h <= clock h /\ clock h + allowance h <= 7 * copies h.
Proof.
  induction h as [|h [L U]]; [cbv; lia|].
  unfold copies in *. rewrite jumps_S, clock_S. pose proof (jumps_le h).
  unfold allowance in *.
  destruct (changes h) eqn:C.
  - replace (S h - S (jumps h)) with (h - jumps h) by lia.
    rewrite Nat.pow_succ_r'. split; nia.
  - pose proof (ordinary_extra h C).
    replace (S h - jumps h) with (S (h - jumps h)) by lia.
    rewrite Nat.pow_succ_r'. split; nia.
Qed.

Theorem clock_between_powers h : 1 <= h -> 3 ^ h <= clock h /\ clock h <= 112 * h * h * 3 ^ h.
Proof.
  intros H. destruct (clock_sandwich h) as [L U]. unfold copies in *.
  pose proof (jumps_le h) as J. pose proof (jumps_log h H) as G.
  assert (S3 : 3 ^ h = 3 ^ (h - jumps h) * 3 ^ jumps h)
    by (rewrite <- Nat.pow_add_r; f_equal; lia).
  assert (F : 4 ^ jumps h = 2 ^ jumps h * 2 ^ jumps h)
    by (rewrite <- Nat.pow_mul_l; reflexivity).
  assert (M : 3 ^ jumps h <= 4 ^ jumps h) by (apply Nat.pow_le_mono_l; lia).
  assert (P : 1 <= 3 ^ jumps h) by (pose proof (Nat.pow_nonzero 3 (jumps h) ltac:(lia)); lia).
  split.
  - rewrite S3. nia.
  - (* t(h) 3^J <= 7 3^h 4^J <= 7 3^h 16 h^2 *)
    assert (A : clock h * 3 ^ jumps h <= 7 * 3 ^ h * 4 ^ jumps h) by (rewrite S3; nia).
    assert (B : 4 ^ jumps h <= 16 * h * h) by nia.
    assert (D : 7 * 3 ^ h * 4 ^ jumps h <= 112 * h * h * 3 ^ h)
      by (pose proof (Nat.mul_le_mono_l _ _ (7 * 3 ^ h) B); nia).
    nia.
Qed.

(* ------------------------------------------------------------------ *)
(* No fixed multiple of 3^h covers the walk, and its exponent.         *)
(* ------------------------------------------------------------------ *)

Lemma jumps_pass d h : threshold d < h -> d < jumps h.
Proof.
  intros H. destruct (walk_invariant h ltac:(lia)) as (_ & [_ Hi] & _).
  destruct (le_lt_dec (jumps h) d) as [L|L]; [|exact L].
  destruct (Nat.eq_dec (jumps h) d) as [E|Ne]; [rewrite E in Hi; lia|].
  pose proof (threshold_mono (jumps h) d ltac:(lia)). lia.
Qed.

Theorem clock_ratio_unbounded C : exists H, forall h, H <= h -> C * 3 ^ h < clock h.
Proof.
  destruct (poly_exp 3 4 C 0 ltac:(lia)) as [D HD].
  exists (S (threshold D)). intros h Hh.
  pose proof (jumps_pass D h ltac:(lia)) as J.
  specialize (HD (jumps h) ltac:(lia)). rewrite Nat.pow_0_r, Nat.mul_1_r in HD.
  destruct (clock_sandwich h) as [L _]. unfold copies in L.
  pose proof (jumps_le h).
  assert (S3 : 3 ^ h = 3 ^ (h - jumps h) * 3 ^ jumps h)
    by (rewrite <- Nat.pow_add_r; f_equal; lia).
  assert (P : 1 <= 3 ^ (h - jumps h))
    by (pose proof (Nat.pow_nonzero 3 (h - jumps h) ltac:(lia)); lia).
  rewrite S3. nia.
Qed.

Theorem clock_exponent_above p q : 3 ^ q < 2 ^ p ->
  exists H, forall h, H <= h -> clock h ^ q < (2 ^ (h + 1)) ^ p.
Proof.
  intros Hpq. destruct (poly_exp (3 ^ q) (2 ^ p) (112 ^ q) (2 * q) Hpq) as [H0 HH].
  exists (S H0). intros h Hh.
  destruct (clock_between_powers h ltac:(lia)) as [_ U].
  apply Nat.le_lt_trans with ((112 * h * h * 3 ^ h) ^ q).
  { apply Nat.pow_le_mono_l. exact U. }
  replace ((112 * h * h * 3 ^ h) ^ q) with (112 ^ q * h ^ (2 * q) * (3 ^ q) ^ h).
  2:{ rewrite !Nat.pow_mul_l, <- !Nat.pow_mul_r.
      replace (2 * q) with (q + q) by lia. rewrite Nat.pow_add_r.
      rewrite (Nat.mul_comm q h). ring. }
  apply Nat.lt_le_trans with ((2 ^ p) ^ h); [apply HH; lia|].
  rewrite <- !Nat.pow_mul_r. apply Nat.pow_le_mono_r; nia.
Qed.

Theorem clock_exponent_below p q : 2 ^ p < 3 ^ q ->
  exists H, forall h, H <= h -> (2 ^ (h + 1)) ^ p < clock h ^ q.
Proof.
  intros Hpq. destruct (poly_exp (2 ^ p) (3 ^ q) (2 ^ p) 0 Hpq) as [H0 HH].
  exists (S H0). intros h Hh.
  destruct (clock_between_powers h ltac:(lia)) as [L _].
  apply Nat.lt_le_trans with ((3 ^ h) ^ q).
  - specialize (HH h ltac:(lia)). rewrite Nat.pow_0_r, Nat.mul_1_r in HH.
    replace ((2 ^ (h + 1)) ^ p) with (2 ^ p * (2 ^ p) ^ h).
    2:{ rewrite <- !Nat.pow_mul_r, <- Nat.pow_add_r. f_equal. nia. }
    replace ((3 ^ h) ^ q) with ((3 ^ q) ^ h) by (rewrite <- !Nat.pow_mul_r; f_equal; lia).
    exact HH.
  - apply Nat.pow_le_mono_l. exact L.
Qed.

End TreeClockGrowth.

Print Assumptions TreeClockGrowth.clock_through_sixteen.
Print Assumptions TreeClockGrowth.foot_changes_below_134.
Print Assumptions TreeClockGrowth.clock_below_329_through_133.
Print Assumptions TreeClockGrowth.clock_jumps_at_134.
Print Assumptions TreeClockGrowth.clock_sandwich.
Print Assumptions TreeClockGrowth.clock_between_powers.
Print Assumptions TreeClockGrowth.clock_ratio_unbounded.
Print Assumptions TreeClockGrowth.clock_exponent_above.
Print Assumptions TreeClockGrowth.clock_exponent_below.
