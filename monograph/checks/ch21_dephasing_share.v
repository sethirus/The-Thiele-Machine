(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** The algebra behind "one tick takes at least 4p(1-p) of the coherence".

   Collision weight.  One tick of dephasing at chance p multiplies the block of the state between
   two qubit strings at Hamming distance d by q^d, q = 1 - 2p.  The collision-weight coherence is
   the sum of the squared sizes w >= 0 of the off-diagonal blocks (d >= 1).  So before the tick it
   is  sum w,  after the tick it is  sum w * (q^d)^2.

   Shown here, for a finite list of blocks (w, d):
     tick_keeps_at_most   after <= q^2 * before                         (|q| <= 1, every d >= 1)
     tick_takes_share     before - after >= 4p(1-p) * before            (0 <= p <= 1)
     tick_exact_dist1     after = q^2 * before when every d = 1
     tick_equality_only   if 0 < q^2 < 1 and after = q^2 * before, every block with d >= 2 has w = 0
   and the hinge of the entropy version:
     even_convex_mono                    an even convex function on the line is nondecreasing on [0, oo);
     even_convex_mono_interval           the same on (-c, c), the form the proof uses;
     even_strict_convex_incr_interval    even and strictly convex on (-c, c): strictly increasing on [0, c).

   Coq 8.18, standard library only. *)

Require Import Reals List Lra Lia.
Import ListNotations.
Open Scope R_scope.

Definition block := (R * nat)%type.

Fixpoint before (l : list block) : R :=
  match l with
  | [] => 0
  | (w, _) :: t => w + before t
  end.

Fixpoint after (q : R) (l : list block) : R :=
  match l with
  | [] => 0
  | (w, d) :: t => w * (q ^ d * q ^ d) + after q t
  end.

Definition good (l : list block) : Prop :=
  Forall (fun b => 0 <= fst b /\ (1 <= snd b)%nat) l.

Lemma sq_le_1 : forall q, -1 <= q <= 1 -> 0 <= q * q <= 1.
Proof. intros q H. split; nra. Qed.

Lemma pow_sq_le : forall q d, -1 <= q <= 1 -> (1 <= d)%nat ->
  0 <= q ^ d * q ^ d <= q * q.
Proof.
  intros q d Hq Hd.
  destruct d as [|d]; [lia|].
  clear Hd. induction d as [|d IH].
  - simpl. split; nra.
  - assert (Hs := sq_le_1 q Hq).
    replace (q ^ S (S d) * q ^ S (S d)) with ((q * q) * (q ^ S d * q ^ S d)) by (simpl; ring).
    split; nra.
Qed.

Theorem tick_keeps_at_most : forall q l, -1 <= q <= 1 -> good l ->
  after q l <= q * q * before l.
Proof.
  intros q l Hq Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *.
  - lra.
  - assert (H := pow_sq_le q d Hq Hd). nra.
Qed.

Lemma before_nonneg : forall l, good l -> 0 <= before l.
Proof.
  intros l Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *; lra.
Qed.

Theorem tick_takes_share : forall p l, 0 <= p <= 1 -> good l ->
  before l - after (1 - 2 * p) l >= 4 * p * (1 - p) * before l.
Proof.
  intros p l Hp Hl.
  assert (Hq : -1 <= 1 - 2 * p <= 1) by lra.
  assert (H := tick_keeps_at_most (1 - 2 * p) l Hq Hl).
  nra.
Qed.

Theorem tick_exact_dist1 : forall q l, Forall (fun b : block => snd b = 1%nat) l ->
  after q l = q * q * before l.
Proof.
  intros q l Hl. induction Hl as [|[w d] t Hd Ht IH]; simpl in *.
  - ring.
  - subst d. rewrite IH. simpl. ring.
Qed.

Lemma pow_sq_lt : forall q d, 0 < q * q < 1 -> (2 <= d)%nat ->
  q ^ d * q ^ d < q * q.
Proof.
  intros q d Hq Hd.
  destruct d as [|[|d]]; try lia.
  assert (Hq1 : -1 <= q <= 1) by nra.
  assert (H := pow_sq_le q (S d) Hq1 ltac:(lia)).
  replace (q ^ S (S d) * q ^ S (S d)) with ((q * q) * (q ^ S d * q ^ S d)) by (simpl; ring).
  nra.
Qed.

Theorem tick_equality_only : forall q l, 0 < q * q < 1 -> good l ->
  after q l = q * q * before l ->
  Forall (fun b : block => (2 <= snd b)%nat -> fst b = 0) l.
Proof.
  intros q l Hq Hl. induction Hl as [|[w d] t [Hw Hd] Ht IH]; simpl in *; intro Heq.
  - constructor.
  - assert (Hq1 : -1 <= q <= 1) by nra.
    assert (Ht' := tick_keeps_at_most q t Hq1 Ht).
    assert (Hp := pow_sq_le q d Hq1 Hd).
    assert (Hwd : w * (q ^ d * q ^ d) <= w * (q * q)) by nra.
    assert (E1 : after q t = q * q * before t) by nra.
    assert (E2 : w * (q ^ d * q ^ d) = w * (q * q)) by nra.
    constructor.
    + simpl. intro H2. assert (Hlt := pow_sq_lt q d Hq H2). nra.
    + apply IH. exact E1.
Qed.

(* 1 - (1-2p)^2 = 4p(1-p): the share is the same for p and 1 - p. *)
Lemma share_identity : forall p, 1 - (1 - 2 * p) * (1 - 2 * p) = 4 * p * (1 - p).
Proof. intro p. ring. Qed.

Lemma share_symmetric : forall p, 4 * p * (1 - p) = 4 * (1 - p) * (1 - (1 - p)).
Proof. intro p. ring. Qed.

(* The proved share 2p' is never more than 4p(1-p), p' = min(p, 1-p). *)
Lemma share_improves : forall p, 0 <= p <= 1 -> 2 * Rmin p (1 - p) <= 4 * p * (1 - p).
Proof.
  intros p Hp. unfold Rmin. destruct (Rle_dec p (1 - p)); nra.
Qed.

(* The hinge of the entropy version: the second derivative k(s) of the relative entropy along the
   segment is even and convex, hence nondecreasing on [0, oo). *)
Theorem even_convex_mono : forall k : R -> R,
  (forall s, k (- s) = k s) ->
  (forall x y t, 0 <= t <= 1 -> k (t * x + (1 - t) * y) <= t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a <= b -> k a <= k b.
Proof.
  intros k Heven Hconv a b [Ha Hab].
  destruct (Req_dec b 0) as [Hb0|Hb0].
  - assert (a = 0) by lra. subst. lra.
  - assert (Hb : 0 < b) by lra.
    set (t := (a + b) / (2 * b)).
    assert (Ht : 0 <= t <= 1).
    { unfold t. split.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra. }
    assert (Ea : a = t * b + (1 - t) * (- b)).
    { unfold t. field. lra. }
    assert (H := Hconv b (- b) t Ht).
    rewrite <- Ea in H. rewrite Heven in H. lra.
Qed.

(* The same on an open interval (-c, c), which is how it is used: k(s) is defined and convex only for
   |s| < 1, and when rho is singular k grows without bound as s -> 1, so k need not extend to a convex
   function on the whole line. *)
Theorem even_convex_mono_interval : forall (c : R) (k : R -> R),
  (forall s, - c < s < c -> k (- s) = k s) ->
  (forall x y t, - c < x < c -> - c < y < c -> 0 <= t <= 1 ->
     k (t * x + (1 - t) * y) <= t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a <= b -> b < c -> k a <= k b.
Proof.
  intros c k Heven Hconv a b [Ha Hab] Hbc.
  destruct (Req_dec b 0) as [Hb0|Hb0].
  - assert (a = 0) by lra. subst. lra.
  - assert (Hb : 0 < b) by lra.
    set (t := (a + b) / (2 * b)).
    assert (Ht : 0 <= t <= 1).
    { unfold t. split.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra.
      - apply Rmult_le_reg_r with (2 * b); [lra|]. field_simplify; lra. }
    assert (Ea : a = t * b + (1 - t) * (- b)).
    { unfold t. field. lra. }
    assert (H := Hconv b (- b) t ltac:(lra) ltac:(lra) Ht).
    rewrite <- Ea in H. rewrite (Heven b ltac:(lra)) in H. lra.
Qed.

(* Strict version: an even, strictly convex k on (-c, c) is strictly increasing on [0, c).  This gives
   the strict inequality D(N_p rho || Pi rho) < (1-2p)^2 D(rho || Pi rho) when 0 < p < 1, p <> 1/2
   and rho has coherence. *)
Theorem even_strict_convex_incr_interval : forall (c : R) (k : R -> R),
  (forall s, - c < s < c -> k (- s) = k s) ->
  (forall x y t, - c < x < c -> - c < y < c -> x <> y -> 0 < t < 1 ->
     k (t * x + (1 - t) * y) < t * k x + (1 - t) * k y) ->
  forall a b, 0 <= a < b -> b < c -> k a < k b.
Proof.
  intros c k Heven Hconv a b [Ha Hab] Hbc.
  assert (Hb : 0 < b) by lra.
  set (t := (a + b) / (2 * b)).
  assert (Ht : 0 < t < 1).
  { unfold t. split.
    - apply Rmult_lt_reg_r with (2 * b); [lra|]. field_simplify; lra.
    - apply Rmult_lt_reg_r with (2 * b); [lra|]. field_simplify; lra. }
  assert (Ea : a = t * b + (1 - t) * (- b)).
  { unfold t. field. lra. }
  assert (H := Hconv b (- b) t ltac:(lra) ltac:(lra) ltac:(lra) Ht).
  rewrite <- Ea in H. rewrite (Heven b ltac:(lra)) in H. lra.
Qed.

Print Assumptions tick_takes_share.
Print Assumptions tick_equality_only.
Print Assumptions even_convex_mono.
Print Assumptions even_convex_mono_interval.
Print Assumptions even_strict_convex_incr_interval.
