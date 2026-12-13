(* SCOPE NOTE: standalone proof scope. For Claim T25b part (i) the specified
   minimum-room clean tree walk is written out here move by move, as the
   math spec's Theorem "A tree in its least room" (i) and chapter twenty-two
   describe it, on the reversible penny game on a complete binary tree with
   heap addresses, and checked against a referee for every height.  The climb
   rule, the thresholds and the clock t(h) are copied word for word from
   ch22_tree_clock_growth.v.  Nothing here says the walk is the fastest, or
   that its room is the least (that is cited). *)
(* Chapter twenty-two: the clean tree walk, move by move.

   The game.  The tree of height H has the addresses with at most H + 1
   binary digits: the root is 1 and the children of v are 2v and 2v + 1, as
   in ch22_wide.py.  A board says which nodes hold a penny.  A move toggles
   one node.  A leaf can always be toggled; any other node only while both
   its children hold a penny.  The referee [play H room] runs a list of moves
   and keeps count of the pennies down; a placement needs the count below the
   room.  It answers None at the first move that breaks a rule.

   The walk.  [clean h v] leaves a penny alone on v, the root of a subtree of
   height h.  A leaf is one placement.  For h >= 1, with the foot k the last
   room threshold below h (k = g(Delta(h) - 1) on the page) and m = h - k:
     going in   for i = 1..m put a penny on the left child of the i-th node
                down the right edge by the walk of height h - i, then on the
                node at the foot by the walk of height k;
     the climb  [strip v m]: leave a penny alone on v over the m edge nodes
                above the foot: with a the largest power of two below m,
                climb the lowest a clean, keep that endpoint, climb the
                remaining m - a clean, undo the first climb;
     going out  going in, run backwards.
   The room is h + Delta(h) = h + jumps h + 1 (jumps_is_least: Delta(h) - 1
   is the least d with h <= threshold d).

     clock_is_page_sum            t(h) = 2 (t(h-1) + ... + t(k) + t(k)) + s(m),
                                  the page's sum, for the clock defined by
                                  the two clock rules
     clean_walk_ok                the walk at any v of any height h, from any
                                  board with nothing at or below v and n
                                  pennies down, in room n + h + Delta(h):
                                  every move legal, ends with v added and
                                  nothing else changed; and run backwards
                                  from there it comes back
     tree_walk_legal_and_clean    the whole tree, every height H: every move
                                  legal in room H + Delta(H), ending with a
                                  penny on the root alone
     tree_walk_never_over_room    after every move the count is the number of
                                  pennies on the board and at most the room
     tree_walk_length             the walk takes exactly t(H) moves
     subtree_walk                 the same for a subtree inside a bigger board
   and by computation: the lengths 1, 5, 21, 65, 199, 599, 2397 for heights
   zero to six, the referee's verdict through height four, and that one slot
   fewer stops the walk through height four. *)

From Coq Require Import Arith Lia PArith List Bool.
Import ListNotations.

Module TreeWalk.

(* ------------------------------------------------------------------ *)
(* The climb rule, the thresholds and the clock, copied word for word  *)
(* from ch22_tree_clock_growth.v.                                      *)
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


(* ------------------------------------------------------------------ *)
(* More about the thresholds and the foot.                             *)
(* ------------------------------------------------------------------ *)

Lemma threshold_le_iff i j : threshold i <= threshold j <-> i <= j.
Proof.
  split; intros L.
  - destruct (le_lt_dec i j) as [A|A]; [exact A|].
    pose proof (threshold_mono j i A). lia.
  - destruct (Nat.eq_dec i j) as [->|N]; [lia|].
    pose proof (threshold_mono i j ltac:(lia)). lia.
Qed.

Lemma jumps_threshold d : jumps (threshold d) = d.
Proof.
  destruct d as [|d]; [reflexivity|].
  pose proof (threshold_ge (S d)).
  destruct (walk_invariant (threshold (S d)) ltac:(lia)) as (J & [Lo Hi] & _).
  set (x := jumps (threshold (S d))) in *. set (y := threshold (S d)) in *.
  apply (proj1 (threshold_le_iff _ _)) in Hi.
  assert (x - 1 < S d).
  { destruct (le_lt_dec (S d) (x - 1)) as [A|A]; [|exact A].
    apply (proj2 (threshold_le_iff _ _)) in A. fold y in A. exfalso.
    apply (Nat.lt_irrefl y). eapply Nat.le_lt_trans; [exact A|exact Lo]. }
  lia.
Qed.

Lemma jumps_mono i j : i <= j -> jumps i <= jumps j.
Proof.
  induction 1 as [|j _ IH]; [lia|].
  rewrite jumps_S. destruct (changes j); lia.
Qed.

(* On the page the extra room is Delta(h), the least d with h <= g(d), where
   g(d) = threshold (d - 1).  So Delta(h) - 1 is the least d with
   h <= threshold d, and that is [jumps h]. *)
Lemma jumps_is_least h : h <= threshold (jumps h) /\
  forall d, h <= threshold d -> jumps h <= d.
Proof.
  destruct (Nat.eq_dec h 0) as [->|Z]; [unfold jumps; simpl; split; [lia|intros; lia]|].
  destruct (walk_invariant h ltac:(lia)) as (J & [Lo Hi] & _).
  split; [exact Hi|]. intros d Hd.
  destruct (le_lt_dec (jumps h) d) as [A|A]; [exact A|].
  assert (threshold d <= threshold (jumps h - 1)) by (apply threshold_le_iff; lia).
  lia.
Qed.

(* The foot of the walk at height h: the last threshold below h. *)
Definition foot h := threshold (jumps h - 1).

Lemma foot_facts h : 1 <= h ->
  1 <= jumps h /\ foot h < h /\ h - foot h <= 2 ^ (foot h + (jumps h - 1)) /\
  jumps (foot h) = jumps h - 1 /\ edge h = h - foot h.
Proof.
  intros H1. destruct (walk_invariant h H1) as (J & [Lo Hi] & E). unfold foot.
  split; [exact J|]. split; [exact Lo|]. split.
  - replace (jumps h) with (S (jumps h - 1)) in Hi at 1 by lia. simpl in Hi. lia.
  - split; [apply jumps_threshold|exact E].
Qed.

(* ------------------------------------------------------------------ *)
(* The clock as the page's sum: t(h) = 2 (t(h-1) + ... + t(k) + t(k))  *)
(* + s(m), with k the foot and m = h - k.                              *)
(* ------------------------------------------------------------------ *)

(* dsum e j = t(j-1) + t(j-2) + ... + t(j-e) + t(j-e) *)
Fixpoint dsum (e j : nat) : nat :=
  match e with 0 => clock j | S e => clock (j - 1) + dsum e (j - 1) end.

Theorem clock_is_page_sum h : 1 <= h ->
  clock h = 2 * dsum (h - foot h) h + climb (h - foot h).
Proof.
  induction h as [|h IH]; intros H1; [lia|].
  destruct (Nat.eq_dec h 0) as [->|Z]; [reflexivity|].
  specialize (IH ltac:(lia)).
  destruct (foot_facts h ltac:(lia)) as (J & Lo & _ & _ & E).
  rewrite clock_S. unfold foot in *. rewrite jumps_S.
  unfold changes. destruct (h =? threshold (jumps h)) eqn:C.
  - apply Nat.eqb_eq in C. replace (S (jumps h) - 1) with (jumps h) by lia.
    rewrite <- C. replace (S h - h) with 1 by lia. simpl.
    replace (h - 0) with h by lia. rewrite climb_small by lia. lia.
  - set (k := threshold (jumps h - 1)) in *.
    replace (S h - k) with (S (h - k)) by lia. simpl dsum.
    rewrite ?Nat.sub_0_r. replace (S h - 1) with h by lia. rewrite E.
    pose proof (climb_monotone (h - k)). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Addresses.  The root is 1; the children of v are 2v (xO v) and      *)
(* 2v + 1 (xI v), as in ch22_wide.py.                                  *)
(* ------------------------------------------------------------------ *)

(* The node j steps down the right edge from t. *)
Fixpoint rs (t : positive) (j : nat) : positive :=
  match j with 0 => t | S j => xI (rs t j) end.

Lemma size_rs t j : Pos.size_nat (rs t j) = Pos.size_nat t + j.
Proof. induction j as [|j IH]; simpl; lia. Qed.

Lemma rs_add t i j : rs (rs t i) j = rs t (j + i).
Proof. induction j as [|j IH]; simpl; congruence. Qed.

Lemma rs_xI t j : rs (xI t) j = rs t (S j).
Proof. induction j as [|j IH]; [reflexivity|]. simpl. rewrite IH. reflexivity. Qed.

Lemma rs_inj t i j : rs t i = rs t j -> i = j.
Proof. intros E. apply (f_equal Pos.size_nat) in E. rewrite !size_rs in E. lia. Qed.

Lemma xO_rs t i j : xO (rs t i) <> rs t j.
Proof.
  destruct j as [|j]; simpl; [|discriminate].
  intros E. apply (f_equal Pos.size_nat) in E. simpl in E. rewrite size_rs in E. lia.
Qed.

(* [under v u]: u is v or lies below v. *)
Fixpoint under (v u : positive) : bool :=
  Pos.eqb u v || match u with xO u' | xI u' => under v u' | xH => false end.

Lemma under_refl v : under v v = true.
Proof. destruct v; simpl; rewrite ?Pos.eqb_refl; reflexivity. Qed.

Lemma under_trans a b c : under a b = true -> under b c = true -> under a c = true.
Proof.
  intros AB. induction c as [c IH|c IH|]; simpl; intros BC;
    apply orb_true_iff in BC; destruct BC as [BC|BC];
    try (apply Pos.eqb_eq in BC; subst; exact AB);
    try discriminate; rewrite (IH BC); apply orb_true_r.
Qed.

Lemma under_size v u : under v u = true -> Pos.size_nat v <= Pos.size_nat u.
Proof.
  induction u as [u IH|u IH|]; simpl; intros E; apply orb_true_iff in E;
    destruct E as [E|E]; try (apply Pos.eqb_eq in E; subst; simpl; lia);
    try discriminate; specialize (IH E); lia.
Qed.

Lemma under_xO v : under v (xO v) = true.
Proof. simpl. rewrite under_refl. apply orb_true_r. Qed.
Lemma under_xI v : under v (xI v) = true.
Proof. simpl. rewrite under_refl. apply orb_true_r. Qed.

Lemma under_left v u : under (xO v) u = true -> under v u = true.
Proof. apply under_trans, under_xO. Qed.
Lemma under_right v u : under (xI v) u = true -> under v u = true.
Proof. apply under_trans, under_xI. Qed.

Lemma under_not_above a u : under a u = true -> Pos.size_nat u < Pos.size_nat a -> False.
Proof. intros E L. apply under_size in E. lia. Qed.

Lemma under_step v u : under v (xO u) = Pos.eqb (xO u) v || under v u /\
  under v (xI u) = Pos.eqb (xI u) v || under v u.
Proof. split; reflexivity. Qed.

(* Two nodes above a third lie one above the other. *)
Lemma under_chain a b u : under a u = true -> under b u = true ->
  Pos.size_nat a <= Pos.size_nat b -> under a b = true.
Proof.
  induction u as [u IH|u IH|]; intros A B L.
  - destruct (under_step a u) as [_ Ea]. destruct (under_step b u) as [_ Eb].
    rewrite Ea in A. rewrite Eb in B.
    destruct (Pos.eqb_spec (xI u) b) as [<-|Nb]; [rewrite Ea, A; reflexivity|].
    destruct (Pos.eqb_spec (xI u) a) as [<-|Na].
    + simpl in B. apply under_size in B. simpl in L. lia.
    + exact (IH A B L).
  - destruct (under_step a u) as [Ea _]. destruct (under_step b u) as [Eb _].
    rewrite Ea in A. rewrite Eb in B.
    destruct (Pos.eqb_spec (xO u) b) as [<-|Nb]; [rewrite Ea, A; reflexivity|].
    destruct (Pos.eqb_spec (xO u) a) as [<-|Na].
    + simpl in B. apply under_size in B. simpl in L. lia.
    + exact (IH A B L).
  - simpl in A, B. rewrite orb_false_r in A, B. apply Pos.eqb_eq in A, B. subst. apply under_refl.
Qed.

Lemma under_apart v u : under (xO v) u = true -> under (xI v) u = true -> False.
Proof.
  intros A B. pose proof (under_chain _ _ _ A B ltac:(simpl; lia)) as C.
  destruct (under_step (xO v) v) as [_ E]. rewrite E in C.
  destruct (Pos.eqb_spec (xI v) (xO v)) as [D|_]; [discriminate|].
  apply (under_not_above _ _ C). simpl. lia.
Qed.

Lemma under_split v u : under v u = true -> u <> v ->
  under (xO v) u = true \/ under (xI v) u = true.
Proof.
  induction u as [u IH|u IH|]; intros E N.
  - destruct (under_step v u) as [_ Ev]. rewrite Ev in E.
    destruct (Pos.eqb_spec (xI u) v) as [|_]; [congruence|]. simpl in E.
    destruct (Pos.eqb_spec u v) as [->|M]; [right; apply under_refl|].
    destruct (IH E M) as [A|A]; [left|right]; rewrite (proj2 (under_step _ u)), A;
      apply orb_true_r.
  - destruct (under_step v u) as [Ev _]. rewrite Ev in E.
    destruct (Pos.eqb_spec (xO u) v) as [|_]; [congruence|]. simpl in E.
    destruct (Pos.eqb_spec u v) as [->|M]; [left; apply under_refl|].
    destruct (IH E M) as [A|A]; [left|right]; rewrite (proj1 (under_step _ u)), A;
      apply orb_true_r.
  - simpl in E. rewrite orb_false_r in E. apply Pos.eqb_eq in E. congruence.
Qed.

Lemma under_root u : under 1 u = true.
Proof.
  induction u as [u IH|u IH|]; [rewrite (proj2 (under_step 1 u)), IH|
    rewrite (proj1 (under_step 1 u)), IH|]; reflexivity || apply orb_true_r.
Qed.

Lemma under_rs v j : under v (rs v j) = true.
Proof.
  induction j as [|j IH]; [apply under_refl|].
  simpl rs. rewrite (proj2 (under_step v _)), IH. apply orb_true_r.
Qed.

(* The region the walk down the right edge from u prepares, e steps long:
   the left subtrees along the way and the subtree at the foot. *)
Fixpoint region (u : positive) (e : nat) (w : positive) : bool :=
  match e with 0 => under u w | S e => under (xO u) w || region (xI u) e w end.

(* The roots it leaves held: the left children along the way and the foot. *)
Fixpoint dset (u : positive) (e : nat) (w : positive) : bool :=
  match e with 0 => Pos.eqb w u | S e => Pos.eqb w (xO u) || dset (xI u) e w end.

Lemma region_under u e w : region u e w = true -> under u w = true.
Proof.
  revert u. induction e as [|e IH]; intros u E; simpl in E; [exact E|].
  apply orb_true_iff in E. destruct E as [E|E].
  - apply under_left, E.
  - apply under_right, IH, E.
Qed.

Lemma region_below u e w : region u (S e) w = true -> Pos.size_nat u < Pos.size_nat w.
Proof.
  simpl. intros E. apply orb_true_iff in E. destruct E as [E|E].
  - apply under_size in E. simpl in E. lia.
  - apply region_under, under_size in E. simpl in E. lia.
Qed.

Lemma dset_region u e w : dset u e w = true -> region u e w = true.
Proof.
  revert u. induction e as [|e IH]; intros u E; cbn [dset region] in *.
  - apply Pos.eqb_eq in E. subst. apply under_refl.
  - apply orb_true_iff in E. destruct E as [E|E].
    + apply Pos.eqb_eq in E. subst. rewrite under_refl. reflexivity.
    + rewrite (IH _ E). apply orb_true_r.
Qed.

Lemma dset_foot u e : dset u e (rs u e) = true.
Proof.
  revert u. induction e as [|e IH]; intros u; cbn [dset].
  - apply Pos.eqb_refl.
  - rewrite <- rs_xI, IH. apply orb_true_r.
Qed.

Lemma dset_left u e j : j < e -> dset u e (xO (rs u j)) = true.
Proof.
  revert u j. induction e as [|e IH]; intros u j L; [lia|]. cbn [dset].
  destruct j as [|j]; [cbn [rs]; rewrite Pos.eqb_refl; reflexivity|].
  rewrite <- rs_xI, IH by lia. apply orb_true_r.
Qed.

Lemma dset_edge u e j : j < e -> dset u e (rs u j) = false.
Proof.
  revert u j. induction e as [|e IH]; intros u j L; [lia|]. cbn [dset].
  apply orb_false_iff. destruct j as [|j].
  - cbn [rs]. split.
    + apply Pos.eqb_neq. intros E. apply (f_equal Pos.size_nat) in E. simpl in E. lia.
    + destruct (dset (xI u) e u) eqn:D; [|reflexivity].
      apply dset_region, region_under in D. exfalso.
      apply (under_not_above _ _ D). simpl. lia.
  - split; [apply Pos.eqb_neq; cbn [rs]; discriminate|].
    rewrite <- rs_xI. apply IH. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The game.                                                           *)
(* ------------------------------------------------------------------ *)

Section Game.

(* The height of the whole tree.  Its nodes are the addresses with at
   most H + 1 binary digits; those with exactly H + 1 are the leaves. *)
Variable H : nat.

Definition board := positive -> bool.

(* A move toggles one node. *)
Definition flip (f : board) (v : positive) : board :=
  fun u => if Pos.eqb u v then negb (f v) else f u.

(* v may be toggled: it is a node of the tree, and if it is not a leaf both
   its children hold a penny. *)
Definition ready (f : board) (v : positive) : bool :=
  (Pos.size_nat v <=? S H) &&
  (if Pos.size_nat v <=? H then f (xO v) && f (xI v) else true).

(* The referee.  It keeps the board and the number of pennies on it; a
   placement needs that number to be below the room.  It answers None at
   the first move that breaks a rule. *)
Fixpoint play (room : nat) (f : board) (n : nat) (w : list positive) : option (board * nat) :=
  match w with
  | [] => Some (f, n)
  | v :: w' =>
      if ready f v && (f v || (n <? room))
      then play room (flip f v) (if f v then n - 1 else S n) w'
      else None
  end.

Lemma flip_at f v : flip f v v = negb (f v).
Proof. unfold flip. rewrite Pos.eqb_refl. reflexivity. Qed.

Lemma flip_off f v u : u <> v -> flip f v u = f u.
Proof. intros N. unfold flip. destruct (Pos.eqb_spec u v); congruence. Qed.

Lemma play_app_some room f n w1 w2 g c :
  play room f n w1 = Some (g, c) -> play room f n (w1 ++ w2) = play room g c w2.
Proof.
  revert f n. induction w1 as [|v w1 IH]; intros f n P; simpl in *.
  - congruence.
  - destruct (ready f v && (f v || (n <? room))); [apply IH, P|discriminate].
Qed.

Lemma ready_yes f v : Pos.size_nat v <= S H ->
  (Pos.size_nat v <= H -> f (xO v) = true /\ f (xI v) = true) -> ready f v = true.
Proof.
  intros A B. unfold ready. apply andb_true_iff. split; [apply Nat.leb_le; exact A|].
  destruct (Pos.size_nat v <=? H) eqn:E; [|reflexivity].
  apply Nat.leb_le in E. destruct (B E) as [-> ->]. reflexivity.
Qed.

Lemma play_place room f n v : ready f v = true -> f v = false -> n < room ->
  play room f n [v] = Some (flip f v, S n).
Proof.
  intros R F L. simpl. rewrite R, F, (proj2 (Nat.ltb_lt _ _) L). reflexivity.
Qed.

Lemma play_lift room f n v : ready f v = true -> f v = true ->
  play room f (S n) [v] = Some (flip f v, n).
Proof. intros R F. simpl. rewrite R, F. simpl. rewrite Nat.sub_0_r. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The climb up the right edge (the page's chain play).                *)
(* ------------------------------------------------------------------ *)

(* [strip t n] leaves a penny alone on t, climbing the n nodes
   rs t (n-1), ..., rs t 0 = t from below.  With a the largest power of two
   below n: climb the lowest a nodes clean, keep that endpoint, climb the
   remaining n - a clean, and undo the first climb while holding t. *)
Fixpoint strip_f (fuel : nat) (t : positive) (n : nat) : list positive :=
  match fuel with
  | 0 => []
  | S fu =>
      match n with
      | 0 => []
      | 1 => [t]
      | _ => let a := 2 ^ Nat.log2 (n - 1) in
             let low := strip_f fu (rs t (n - a)) a in
             low ++ strip_f fu t (n - a) ++ rev low
      end
  end.

Definition strip t n := strip_f n t n.

Lemma strip_f_one fu t : strip_f (S fu) t 1 = [t].
Proof. reflexivity. Qed.

Lemma strip_f_split fu t n : 2 <= n ->
  strip_f (S fu) t n =
  strip_f fu (rs t (n - 2 ^ Nat.log2 (n - 1))) (2 ^ Nat.log2 (n - 1))
  ++ strip_f fu t (n - 2 ^ Nat.log2 (n - 1))
  ++ rev (strip_f fu (rs t (n - 2 ^ Nat.log2 (n - 1))) (2 ^ Nat.log2 (n - 1))).
Proof. intros L. destruct n as [|[|n]]; [lia|lia|reflexivity]. Qed.

Lemma strip_length : forall fuel t n, 1 <= n <= fuel -> length (strip_f fuel t n) = climb n.
Proof.
  induction fuel as [|fu IH]; intros t n L; [lia|].
  destruct (Nat.eq_dec n 1) as [->|N1]; [reflexivity|].
  destruct (split_point n ltac:(lia)) as [[A B] C].
  rewrite strip_f_split, climb_split by lia.
  rewrite !app_length, rev_length, !IH by lia. lia.
Qed.

Lemma half_fits n q : 2 <= n -> n <= 2 ^ q ->
  1 <= q /\ 2 ^ Nat.log2 (n - 1) <= 2 ^ (q - 1).
Proof.
  intros A B. destruct q as [|q]; [simpl in B; lia|]. split; [lia|].
  apply Nat.pow_le_mono_r; [lia|].
  assert (Nat.log2 (n - 1) < S q) by (apply Nat.log2_lt_pow2; lia).
  lia.
Qed.

(* What the climb does, forwards and backwards.  The chain rests on
   rs t n and on the left children of its nodes, which hold pennies that
   stay; the chain itself starts empty.  Up to 2^q nodes the climb never
   has more than q + 1 pennies on the chain. *)
Lemma strip_ok : forall fuel q n t, 1 <= n <= fuel -> n <= 2 ^ q ->
  Pos.size_nat t + n <= S H ->
  forall room f c,
    f (rs t n) = true ->
    (forall j, j < n -> f (xO (rs t j)) = true) ->
    (forall j, j < n -> f (rs t j) = false) ->
    c + q + 1 <= room ->
    (exists g, play room f c (strip_f fuel t n) = Some (g, S c) /\
               forall u, g u = flip f t u) /\
    (forall b, (forall u, b u = flip f t u) ->
       exists g, play room b (S c) (rev (strip_f fuel t n)) = Some (g, c) /\
                 forall u, g u = f u).
Proof.
  induction fuel as [|fu IH]; intros q n t L Q Sz room f c Base Left Off Room; [lia|].
  destruct (Nat.eq_dec n 1) as [->|N1].
  - (* one node *)
    rewrite strip_f_one. simpl rev.
    assert (R : forall b, b (xO t) = f (xO t) -> b (xI t) = f (xI t) -> ready b t = true).
    { intros b E1 E2. apply ready_yes; [lia|]. intros _. rewrite E1, E2. split.
      - apply (Left 0); lia.
      - apply Base. }
    split.
    + exists (flip f t). split; [|reflexivity].
      apply play_place; [apply R; reflexivity|apply (Off 0); lia|lia].
    + intros b Eb. exists (flip b t). split.
      * apply play_lift.
        -- apply R; rewrite Eb; apply flip_off; [apply (xO_rs t 0 0)|].
           intros E. apply (f_equal Pos.size_nat) in E. simpl in E. lia.
        -- assert (Ft : f t = false) by (apply (Off 0); lia).
           rewrite Eb, flip_at, Ft. reflexivity.
      * intros u. unfold flip at 1. rewrite Eb, Eb.
        destruct (Pos.eqb_spec u t) as [->|N]; [rewrite flip_at, negb_involutive; reflexivity|].
        apply flip_off, N.
  - (* three parts *)
    destruct (split_point n ltac:(lia)) as [[A1 A2] A3].
    destruct (half_fits n q ltac:(lia) Q) as [Q1 Qa].
    set (a := 2 ^ Nat.log2 (n - 1)) in *.
    set (t' := rs t (n - a)).
    rewrite strip_f_split by lia. fold a. fold t'.
    set (low := strip_f fu t' a). set (rest := strip_f fu t (n - a)).
    assert (Tt : t' <> t).
    { unfold t'. intros E. apply (f_equal Pos.size_nat) in E. rewrite size_rs in E. lia. }
    assert (Base' : rs t' a = rs t n) by (unfold t'; rewrite rs_add; f_equal; lia).
    assert (Sz' : Pos.size_nat t' + a <= S H) by (unfold t'; rewrite size_rs; lia).
    (* the first part's conditions, on any board that agrees with f off t and t' *)
    assert (LowOK : forall room' f' c', c' + (q - 1) + 1 <= room' ->
      (forall u, u <> t -> u <> t' -> f' u = f u) -> f' t' = false ->
      (exists g, play room' f' c' low = Some (g, S c') /\ forall u, g u = flip f' t' u) /\
      (forall b, (forall u, b u = flip f' t' u) ->
         exists g, play room' b (S c') (rev low) = Some (g, c') /\ forall u, g u = f' u)).
    { intros room' f' c' R' Ag Ft. apply (IH (q - 1)); try lia.
      - rewrite Base', Ag; [apply Base| |].
        + intros E. apply (f_equal Pos.size_nat) in E. rewrite size_rs in E. lia.
        + rewrite <- Base'. unfold t'. intros E. apply (f_equal Pos.size_nat) in E.
          rewrite !size_rs in E. lia.
      - intros j Lj. unfold t'. rewrite rs_add, Ag.
        + apply Left. lia.
        + apply (xO_rs t _ 0).
        + apply xO_rs.
      - intros j Lj. destruct j as [|j]; [exact Ft|].
        unfold t'. rewrite rs_add, Ag.
        + apply Off. lia.
        + intros E. apply (f_equal Pos.size_nat) in E. rewrite size_rs in E. lia.
        + intros E. apply rs_inj in E. lia. }
    (* the second part's conditions, on any board that agrees with f off t and t'
       and holds t' *)
    assert (RestOK : forall room' f' c', c' + (q - 1) + 1 <= room' ->
      (forall u, u <> t -> u <> t' -> f' u = f u) -> f' t' = true -> f' t = false ->
      (exists g, play room' f' c' rest = Some (g, S c') /\ forall u, g u = flip f' t u) /\
      (forall b, (forall u, b u = flip f' t u) ->
         exists g, play room' b (S c') (rev rest) = Some (g, c') /\ forall u, g u = f' u)).
    { intros room' f' c' R' Ag Ft' Ft. apply (IH (q - 1)); try lia.
      - exact Ft'.
      - intros j Lj. rewrite Ag.
        + apply Left. lia.
        + apply (xO_rs t _ 0).
        + apply xO_rs.
      - intros j Lj. destruct j as [|j]; [exact Ft|]. rewrite Ag.
        + apply Off. lia.
        + intros E. apply (f_equal Pos.size_nat) in E. rewrite size_rs in E. simpl in E. lia.
        + intros E. apply rs_inj in E. lia. }
    assert (Ft : f t = false) by (apply (Off 0); lia).
    assert (Ft' : f t' = false) by (apply Off; lia).
    split.
    + destruct (LowOK room f c ltac:(lia) (fun _ _ _ => eq_refl) Ft') as [[g1 [P1 E1]] RevLow].
      destruct (RestOK room g1 (S c) ltac:(lia)) as [[g2 [P2 E2]] _].
      { intros u N1' N2'. rewrite E1. apply flip_off, N2'. }
      { rewrite E1, flip_at, Ft'. reflexivity. }
      { rewrite E1, flip_off by exact (not_eq_sym Tt). exact Ft. }
      destruct (LowOK room (flip f t) (S c) ltac:(lia)) as [_ RevLow'].
      { intros u N1' _. apply flip_off, N1'. }
      { rewrite flip_off by exact Tt. exact Ft'. }
      destruct (RevLow' g2) as [g3 [P3 E3]].
      { intros u. rewrite E2. unfold flip. rewrite !E1. unfold flip.
        destruct (Pos.eqb_spec u t), (Pos.eqb_spec u t'), (Pos.eqb_spec t t'), (Pos.eqb_spec t' t);
          congruence. }
      exists g3. split; [|exact E3].
      rewrite (play_app_some _ _ _ _ _ _ _ P1), (play_app_some _ _ _ _ _ _ _ P2). exact P3.
    + intros b Eb.
      rewrite !rev_app_distr, rev_involutive, <- app_assoc.
      destruct (LowOK room b (S c) ltac:(lia)) as [[g1 [P1 E1]] _].
      { intros u N1' _. rewrite Eb. apply flip_off, N1'. }
      { rewrite Eb, flip_off by exact Tt. exact Ft'. }
      destruct (RestOK room (flip f t') (S c) ltac:(lia)) as [_ RevRest].
      { intros u _ N2'. apply flip_off, N2'. }
      { rewrite flip_at, Ft'. reflexivity. }
      { rewrite flip_off by exact (not_eq_sym Tt). exact Ft. }
      destruct (RevRest g1) as [g2 [P2 E2]].
      { intros u. rewrite E1. unfold flip. rewrite !Eb. unfold flip.
        destruct (Pos.eqb_spec u t), (Pos.eqb_spec u t'), (Pos.eqb_spec t t'), (Pos.eqb_spec t' t);
          congruence. }
      destruct (LowOK room f c ltac:(lia) (fun _ _ _ => eq_refl) Ft') as [_ RevLow].
      destruct (RevLow g2 E2) as [g3 [P3 E3]].
      exists g3. split; [|exact E3].
      rewrite (play_app_some _ _ _ _ _ _ _ P1), (play_app_some _ _ _ _ _ _ _ P2). exact P3.
Qed.

(* ------------------------------------------------------------------ *)
(* The clean walk, move by move.                                       *)
(* ------------------------------------------------------------------ *)

(* Going in along the right edge from u, which roots a subtree of height j:
   for e steps put a penny on the left child by [cl], then step right; at
   the foot put a penny on the subtree there by [cl]. *)
Fixpoint down (cl : nat -> positive -> list positive) (u : positive) (e j : nat) : list positive :=
  match e with
  | 0 => cl j u
  | S e => cl (j - 1) (xO u) ++ down cl (xI u) e (j - 1)
  end.

(* The walk that leaves a penny alone on v, the root of a subtree of height
   h.  For h >= 1, with k the foot and m = h - k: going in (the left
   subtrees of heights h - 1, ..., k down the right edge, then the foot of
   height k), the climb of the m edge nodes up to v, and going out (going in
   run backwards).  The fuel only makes the recursion structural. *)
Fixpoint clean_f (fuel h : nat) (v : positive) : list positive :=
  match fuel with
  | 0 => []
  | S fu =>
      match h with
      | 0 => [v]
      | S _ => let m := h - foot h in
               let d := down (clean_f fu) v m h in
               d ++ strip v m ++ rev d
      end
  end.

Definition clean h v := clean_f (S h) h v.

(* The page's room for a clean finish at height h: h + Delta(h). *)
Definition rho h := h + jumps h + 1.

(* What a piece of walk w does for the subtree of height h at v: from any
   board with nothing at or below v and n pennies down, in room n + rho h or
   more, it ends with v also held; and run backwards from there it comes back. *)
Definition CleanOK (w : list positive) (h : nat) (v : positive) : Prop :=
  forall room f n,
    (forall u, under v u = true -> f u = false) ->
    n + rho h <= room ->
    (exists g, play room f n w = Some (g, S n) /\ forall u, g u = flip f v u) /\
    (forall b, (forall u, b u = flip f v u) ->
       exists g, play room b (S n) (rev w) = Some (g, n) /\ forall u, g u = f u).

Lemma down_ok (cl : nat -> positive -> list positive) (top : nat) :
  (forall j u, j < top -> Pos.size_nat u + j = S H -> CleanOK (cl j u) j u) ->
  forall e j u, e <= j -> j - e < top -> j <= top -> Pos.size_nat u + j = S H ->
  forall room f n,
    (forall w, region u e w = true -> f w = false) ->
    (forall i, i < e -> n + i + rho (j - 1 - i) <= room) ->
    n + e + rho (j - e) <= room ->
    (exists g, play room f n (down cl u e j) = Some (g, n + e + 1) /\
               forall w, g w = dset u e w || f w) /\
    (forall b, (forall w, b w = dset u e w || f w) ->
       exists g, play room b (n + e + 1) (rev (down cl u e j)) = Some (g, n) /\
                 forall w, g w = f w).
Proof.
  intros Hcl. induction e as [|e IH]; intros j u L1 L2 L3 Sz room f n Off Ri Re.
  - cbn [down]. replace (j - 0) with j in Re by lia. replace (n + 0 + 1) with (S n) by lia.
    assert (Fu : f u = false) by (apply Off, under_refl).
    destruct (Hcl j u ltac:(lia) Sz room f n Off ltac:(lia)) as [[g [P E]] R].
    assert (Same : forall w, flip f u w = dset u 0 w || f w).
    { intros w. unfold flip. cbn [dset].
      destruct (Pos.eqb_spec w u) as [->|N]; [rewrite Fu; reflexivity|reflexivity]. }
    split.
    + exists g. split; [exact P|]. intros w. rewrite E. apply Same.
    + intros b Eb. apply R. intros w. rewrite Eb. symmetry. apply Same.
  - cbn [down].
    assert (Lft : forall w, under (xO u) w = true -> f w = false).
    { intros w W. apply Off. cbn [region]. rewrite W. reflexivity. }
    assert (Fl : f (xO u) = false) by (apply Lft, under_refl).
    assert (Szl : Pos.size_nat (xO u) + (j - 1) = S H) by (simpl; lia).
    assert (Rl : n + rho (j - 1) <= room).
    { specialize (Ri 0 ltac:(lia)). replace (j - 1 - 0) with (j - 1) in Ri by lia. lia. }
    destruct (Hcl (j - 1) (xO u) ltac:(lia) Szl room f n Lft Rl) as [[g1 [P1 E1]] R1].
    assert (Rgt : forall f', (forall w, w <> xO u -> f' w = f w) ->
              forall w, region (xI u) e w = true -> f' w = false).
    { intros f' Ag w W. rewrite Ag.
      - apply Off. cbn [region]. rewrite W. apply orb_true_r.
      - intros ->. apply region_under in W. exact (under_apart u (xO u) (under_refl _) W). }
    assert (Szr : Pos.size_nat (xI u) + (j - 1) = S H) by (simpl; lia).
    assert (Ri' : forall i, i < e -> S n + i + rho (j - 1 - 1 - i) <= room).
    { intros i Li. specialize (Ri (S i) ltac:(lia)).
      replace (j - 1 - 1 - i) with (j - 1 - S i) by lia. lia. }
    assert (Re' : S n + e + rho (j - 1 - e) <= room).
    { replace (j - 1 - e) with (j - S e) by lia. lia. }
    destruct (IH (j - 1) (xI u) ltac:(lia) ltac:(lia) ltac:(lia) Szr room g1 (S n)) as [[g2 [P2 E2]] _].
    { apply Rgt. intros w N. rewrite E1. apply flip_off, N. }
    { exact Ri'. }
    { exact Re'. }
    destruct (IH (j - 1) (xI u) ltac:(lia) ltac:(lia) ltac:(lia) Szr room (flip f (xO u)) (S n))
      as [_ R2].
    { apply Rgt. intros w N. apply flip_off, N. }
    { exact Ri'. }
    { exact Re'. }
    assert (Same : forall w, dset (xI u) e w || flip f (xO u) w = dset u (S e) w || f w).
    { intros w. cbn [dset]. unfold flip.
      destruct (Pos.eqb_spec w (xO u)) as [->|N].
      - rewrite Fl, orb_true_r. reflexivity.
      - reflexivity. }
    replace (n + S e + 1) with (S n + e + 1) by lia.
    split.
    + exists g2. split.
      * rewrite (play_app_some _ _ _ _ _ _ _ P1). exact P2.
      * intros w. rewrite E2, <- Same. f_equal. apply E1.
    + intros b Eb. rewrite rev_app_distr.
      destruct (R2 b) as [g3 [P3 E3]].
      { intros w. rewrite Eb, Same. reflexivity. }
      destruct (R1 g3 E3) as [g4 [P4 E4]].
      exists g4. split; [|exact E4].
      rewrite (play_app_some _ _ _ _ _ _ _ P3). exact P4.
Qed.

Lemma dset_root u e : 1 <= e -> dset u e u = false.
Proof. intros L. exact (dset_edge u e 0 L). Qed.

Lemma clean_ok : forall fuel h v, h < fuel -> Pos.size_nat v + h = S H ->
  CleanOK (clean_f fuel h v) h v.
Proof.
  induction fuel as [|fu IH]; intros h v L Sz; [lia|].
  destruct h as [|h'].
  - (* a leaf *)
    cbn [clean_f]. intros room f n Off Room.
    assert (Rn : n < room) by (unfold rho, jumps in Room; simpl in Room; lia).
    assert (R : forall b, ready b v = true).
    { intros b. apply ready_yes; [lia|]. intros X. exfalso. lia. }
    assert (Fv : f v = false) by (apply Off, under_refl).
    split.
    + exists (flip f v). split; [apply play_place; [apply R|exact Fv|exact Rn]|reflexivity].
    + intros b Eb. exists (flip b v). simpl rev. split.
      * apply play_lift; [apply R|]. rewrite Eb, flip_at, Fv. reflexivity.
      * intros u. unfold flip at 1. rewrite !Eb. unfold flip.
        destruct (Pos.eqb_spec u v) as [->|N]; [|reflexivity].
        rewrite Pos.eqb_refl, negb_involutive. reflexivity.
  - set (h := S h') in *.
    destruct (foot_facts h ltac:(lia)) as (J & Lo & Mq & Jk & _).
    set (k := foot h) in *. set (m := h - k).
    set (q := k + (jumps h - 1)) in *.
    assert (Cl : clean_f (S fu) h v =
      down (clean_f fu) v m h ++ strip v m ++ rev (down (clean_f fu) v m h)) by reflexivity.
    rewrite Cl. set (d := down (clean_f fu) v m h). unfold strip.
    pose proof (down_ok (clean_f fu) h (fun j u Lj Szj => IH j u ltac:(lia) Szj)) as D.
    intros room f n Off Room.
    (* the room each part needs *)
    assert (Rd : forall n', n' <= S n ->
      (forall i, i < m -> n' + i + rho (h - 1 - i) <= room) /\ n' + m + rho (h - m) <= room).
    { intros n' Ln. unfold rho in *. split.
      - intros i Li. pose proof (jumps_mono (h - 1 - i) h ltac:(lia)). lia.
      - replace (h - m) with k by lia. rewrite Jk. lia. }
    assert (Rs : n + m + 1 + q + 1 <= room) by (unfold rho in Room; lia).
    assert (Szs : Pos.size_nat v + m <= S H) by lia.
    assert (Fv : f v = false) by (apply Off, under_refl).
    assert (OffR : forall f', (forall w, w <> v -> f' w = f w) ->
              forall w, region v m w = true -> f' w = false).
    { intros f' Ag w W. rewrite Ag.
      - apply Off, (region_under _ _ _ W).
      - intros ->. replace m with (S (m - 1)) in W by lia.
        apply region_below in W. lia. }
    (* the climb's conditions on a board that holds what going in left *)
    assert (StripPre : forall f', (forall w, f' w = dset v m w || f w) ->
      f' (rs v m) = true /\ (forall j, j < m -> f' (xO (rs v j)) = true) /\
      (forall j, j < m -> f' (rs v j) = false)).
    { intros f' Ag. split; [|split].
      - rewrite Ag, dset_foot. reflexivity.
      - intros j Lj. rewrite Ag, dset_left by lia. reflexivity.
      - intros j Lj. rewrite Ag, dset_edge by lia. apply Off, under_rs. }
    destruct (Rd n ltac:(lia)) as [Ri0 Re0].
    destruct (Rd (S n) ltac:(lia)) as [Ri1 Re1].
    assert (Dv : dset v m v = false) by (apply dset_root; lia).
    split.
    + destruct (D m h v ltac:(lia) ltac:(lia) ltac:(lia) Sz room f n
        (OffR f (fun _ _ => eq_refl)) Ri0 Re0) as [[g1 [P1 E1]] _].
      destruct (StripPre g1 E1) as (B1 & B2 & B3).
      destruct (strip_ok m q m v ltac:(lia) Mq Szs room g1 (n + m + 1) B1 B2 B3 Rs)
        as [[g2 [P2 E2]] _].
      destruct (D m h v ltac:(lia) ltac:(lia) ltac:(lia) Sz room (flip f v) (S n)) as [_ R3].
      { apply OffR. intros w N. apply flip_off, N. }
      { exact Ri1. }
      { exact Re1. }
      destruct (R3 g2) as [g3 [P3 E3]].
      { intros w. rewrite E2. unfold flip. rewrite !E1, Dv, Fv.
        destruct (Pos.eqb_spec w v) as [->|N]; [rewrite Dv; reflexivity|reflexivity]. }
      exists g3. split; [|exact E3].
      rewrite (play_app_some _ _ _ _ _ _ _ P1), (play_app_some _ _ _ _ _ _ _ P2).
      replace (S (n + m + 1)) with (S n + m + 1) by lia. exact P3.
    + intros b Eb. rewrite !rev_app_distr, rev_involutive, <- app_assoc.
      destruct (D m h v ltac:(lia) ltac:(lia) ltac:(lia) Sz room b (S n)) as [[g1 [P1 E1]] _].
      { apply OffR. intros w N. rewrite Eb. apply flip_off, N. }
      { exact Ri1. }
      { exact Re1. }
      set (f2 := fun w => dset v m w || f w).
      destruct (StripPre f2 (fun w => eq_refl)) as (B1 & B2 & B3).
      destruct (strip_ok m q m v ltac:(lia) Mq Szs room f2 (n + m + 1) B1 B2 B3 Rs) as [_ R2].
      destruct (R2 g1) as [g2 [P2 E2]].
      { intros w. rewrite E1, Eb. unfold flip, f2. cbv beta. rewrite Dv, Fv.
        destruct (Pos.eqb_spec w v) as [->|N]; [rewrite Dv; reflexivity|reflexivity]. }
      destruct (D m h v ltac:(lia) ltac:(lia) ltac:(lia) Sz room f n
        (OffR f (fun _ _ => eq_refl)) Ri0 Re0) as [_ R3].
      destruct (R3 g2 E2) as [g3 [P3 E3]].
      exists g3. split; [|exact E3].
      rewrite (play_app_some _ _ _ _ _ _ _ P1).
      replace (S n + m + 1) with (S (n + m + 1)) by lia.
      rewrite (play_app_some _ _ _ _ _ _ _ P2). exact P3.
Qed.

Lemma clean_walk_ok h v : Pos.size_nat v + h = S H -> CleanOK (clean h v) h v.
Proof. apply clean_ok. lia. Qed.

(* ------------------------------------------------------------------ *)
(* The referee's count is the number of pennies on the board, so it    *)
(* never passing the room means no board does.                         *)
(* ------------------------------------------------------------------ *)

(* The pennies at or below v, in the subtree of height h there. *)
Fixpoint pebbles (f : board) (v : positive) (h : nat) : nat :=
  (if f v then 1 else 0) +
  match h with 0 => 0 | S h => pebbles f (xO v) h + pebbles f (xI v) h end.

Lemma under_same a b : under a b = true -> Pos.size_nat b <= Pos.size_nat a -> a = b.
Proof.
  intros A L. destruct (Pos.eq_dec a b) as [E|N]; [exact E|]. exfalso.
  destruct (under_split a b A (not_eq_sym N)) as [B|B];
    apply under_size in B; simpl in B; lia.
Qed.

Lemma pebbles_out : forall h v f u,
  under v u = false \/ Pos.size_nat v + h < Pos.size_nat u ->
  pebbles (flip f u) v h = pebbles f v h.
Proof.
  induction h as [|h IH]; intros v f u O; cbn [pebbles].
  - rewrite flip_off; [reflexivity|]. intros ->.
    destruct O as [O|O]; [rewrite under_refl in O; discriminate|lia].
  - rewrite flip_off, !IH; [reflexivity| | |].
    + destruct O as [O|O]; [left|right; simpl; lia].
      destruct (under (xI v) u) eqn:E; [|reflexivity]. apply under_right in E. congruence.
    + destruct O as [O|O]; [left|right; simpl; lia].
      destruct (under (xO v) u) eqn:E; [|reflexivity]. apply under_left in E. congruence.
    + intros ->. destruct O as [O|O]; [rewrite under_refl in O; discriminate|lia].
Qed.

Lemma pebbles_in : forall h v f u, under v u = true -> Pos.size_nat u <= Pos.size_nat v + h ->
  pebbles (flip f u) v h + (if f u then 1 else 0) = pebbles f v h + (if f u then 0 else 1).
Proof.
  induction h as [|h IH]; intros v f u A L; cbn [pebbles].
  - assert (v = u) by (apply under_same; [exact A|lia]). subst.
    rewrite flip_at. destruct (f u); reflexivity.
  - destruct (Pos.eq_dec u v) as [->|N].
    + rewrite flip_at, !pebbles_out.
      * destruct (f v); simpl; lia.
      * left. destruct (under (xI v) v) eqn:E; [|reflexivity].
        exfalso. apply (under_not_above _ _ E). simpl. lia.
      * left. destruct (under (xO v) v) eqn:E; [|reflexivity].
        exfalso. apply (under_not_above _ _ E). simpl. lia.
    + rewrite flip_off by exact (not_eq_sym N).
      destruct (under_split v u A N) as [B|B].
      * assert (C : under (xI v) u = false).
        { destruct (under (xI v) u) eqn:E; [|reflexivity]. exfalso. exact (under_apart v u B E). }
        rewrite (pebbles_out h (xI v)) by (left; exact C).
        pose proof (IH (xO v) f u B ltac:(simpl; lia)). destruct (f u), (f v); lia.
      * assert (C : under (xO v) u = false).
        { destruct (under (xO v) u) eqn:E; [|reflexivity]. exfalso. exact (under_apart v u E B). }
        rewrite (pebbles_out h (xO v)) by (left; exact C).
        pose proof (IH (xI v) f u B ltac:(simpl; lia)). destruct (f u), (f v); lia.
Qed.

Lemma play_counts : forall w room f n g c, play room f n w = Some (g, c) ->
  n = pebbles f 1 H -> c = pebbles g 1 H.
Proof.
  induction w as [|v w IH]; intros room f n g c P E; simpl in P; [congruence|].
  destruct (ready f v && (f v || (n <? room))) eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok. destruct Ok as [R _].
  unfold ready in R. apply andb_true_iff in R. destruct R as [R _]. apply Nat.leb_le in R.
  apply (IH _ _ _ _ _ P).
  pose proof (pebbles_in H 1 f v (under_root v) ltac:(simpl; lia)).
  destruct (f v); lia.
Qed.

Lemma play_room : forall w room f n g c, play room f n w = Some (g, c) -> n <= room -> c <= room.
Proof.
  induction w as [|v w IH]; intros room f n g c P L; simpl in P; [congruence|].
  destruct (ready f v && (f v || (n <? room))) eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok. destruct Ok as [_ Ok].
  apply (IH _ _ _ _ _ P). destruct (f v); [lia|].
  simpl in Ok. apply Nat.ltb_lt in Ok. lia.
Qed.

Lemma play_prefix : forall w1 w2 room f n r, play room f n (w1 ++ w2) = Some r ->
  exists g c, play room f n w1 = Some (g, c).
Proof.
  induction w1 as [|v w1 IH]; intros w2 room f n r P; [exists f, n; reflexivity|].
  simpl in *. destruct (ready f v && (f v || (n <? room))); [|discriminate].
  exact (IH _ _ _ _ _ P).
Qed.

End Game.

(* ------------------------------------------------------------------ *)
(* How long the walk is.                                               *)
(* ------------------------------------------------------------------ *)

Lemma down_length (cl : nat -> positive -> list positive) (top : nat) :
  (forall j u, j < top -> length (cl j u) = clock j) ->
  forall e j u, j - e < top -> j <= top -> length (down cl u e j) = dsum e j.
Proof.
  intros Hcl. induction e as [|e IH]; intros j u L1 L2; cbn [down dsum].
  - apply Hcl. lia.
  - rewrite app_length, Hcl, IH by lia. reflexivity.
Qed.

Lemma clean_length : forall fuel h v, h < fuel -> length (clean_f fuel h v) = clock h.
Proof.
  induction fuel as [|fu IH]; intros h v L; [lia|].
  destruct h as [|h']; [reflexivity|].
  set (h := S h') in *.
  destruct (foot_facts h ltac:(lia)) as (_ & Lo & _ & _ & _).
  change (length (down (clean_f fu) v (h - foot h) h ++ strip v (h - foot h)
            ++ rev (down (clean_f fu) v (h - foot h) h)) = clock h).
  rewrite !app_length, rev_length, (down_length (clean_f fu) h) by first [lia | (intros j u Lj; apply IH; lia)].
  unfold strip. rewrite strip_length by lia.
  rewrite (clock_is_page_sum h) by lia. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The walk on the whole tree.                                         *)
(* ------------------------------------------------------------------ *)

Definition empty : board := fun _ => false.

(* Every move of the walk obeys the child rule, a placement always finds a
   free slot in the room H + Delta(H) = H + jumps H + 1, and the walk ends
   with a penny on the root and nowhere else. *)
Theorem tree_walk_legal_and_clean H :
  exists g, play H (H + jumps H + 1) empty 0 (clean H 1) = Some (g, 1) /\
            forall u, g u = Pos.eqb u 1.
Proof.
  destruct (clean_walk_ok H H 1 ltac:(simpl; lia) (H + jumps H + 1) empty 0)
    as [[g [P E]] _]; [reflexivity|unfold rho; lia|].
  exists g. split; [exact P|]. intros u. rewrite E. unfold flip, empty.
  destruct (Pos.eqb u 1); reflexivity.
Qed.

(* After every move the referee's count is the number of pennies on the
   board, and it is at most the room. *)
Theorem tree_walk_never_over_room H : forall i,
  exists g c, play H (H + jumps H + 1) empty 0 (firstn i (clean H 1)) = Some (g, c) /\
              c = pebbles g 1 H /\ c <= H + jumps H + 1.
Proof.
  intros i. destruct (tree_walk_legal_and_clean H) as [g0 [P0 _]].
  rewrite <- (firstn_skipn i (clean H 1)) in P0.
  destruct (play_prefix H _ _ _ _ _ _ P0) as [g [c P]].
  exists g, c. split; [exact P|]. split.
  - apply (play_counts H _ _ _ _ _ _ P).
    assert (Z : forall h v, pebbles empty v h = 0).
    { induction h as [|h IH]; intros v; cbn [pebbles]; [reflexivity|rewrite !IH; reflexivity]. }
    rewrite Z. reflexivity.
  - apply (play_room H _ _ _ _ _ _ P). lia.
Qed.

(* Its length is the clock t(H) of ch22_tree_clock_growth.v. *)
Theorem tree_walk_length H : length (clean H 1) = clock H.
Proof. apply clean_length. lia. Qed.

(* The same three facts for any subtree, inside any board that has nothing
   in it: the walk at v of height h needs only h + Delta(h) slots there. *)
Theorem subtree_walk h v H room f n :
  Pos.size_nat v + h = S H ->
  (forall u, under v u = true -> f u = false) ->
  n + (h + jumps h + 1) <= room ->
  (exists g, play H room f n (clean h v) = Some (g, S n) /\ forall u, g u = flip f v u) /\
  length (clean h v) = clock h.
Proof.
  intros Sz Off Room. split; [|apply clean_length; lia].
  apply (clean_walk_ok H h v Sz room f n Off Room).
Qed.

(* ------------------------------------------------------------------ *)
(* Small sanity checks by computation.                                 *)
(* ------------------------------------------------------------------ *)

Example walk_lengths_through_six :
  map (fun h => length (clean h 1)) (seq 0 7) = [1; 5; 21; 65; 199; 599; 2397].
Proof. vm_compute. reflexivity. Qed.

Example referee_through_four :
  map (fun h => match play h (h + jumps h + 1) empty 0 (clean h 1) with
                | Some (g, c) => (c, g 1%positive, g 2%positive, g 3%positive)
                | None => (0, false, false, false) end) (seq 0 5)
  = [(1, true, false, false); (1, true, false, false); (1, true, false, false);
     (1, true, false, false); (1, true, false, false)].
Proof. vm_compute. reflexivity. Qed.

(* One slot fewer and the referee stops the walk, through height four. *)
Example one_slot_fewer_through_four :
  map (fun h => match play h (h + jumps h) empty 0 (clean h 1) with
                | Some _ => false | None => true end) (seq 0 5)
  = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

End TreeWalk.

Print Assumptions TreeWalk.clock_is_page_sum.
Print Assumptions TreeWalk.clean_walk_ok.
Print Assumptions TreeWalk.tree_walk_legal_and_clean.
Print Assumptions TreeWalk.tree_walk_never_over_room.
Print Assumptions TreeWalk.tree_walk_length.
Print Assumptions TreeWalk.subtree_walk.
