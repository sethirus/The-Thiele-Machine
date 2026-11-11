(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be (latch_state) are restated word for
   word from ch00_the_point.v. *)
(** Shannon's measure of uncertainty, in whole numbers, for the point and
    its outside.

    Taken as given, and stated below as definitions: the outside is finite,
    listed without repeats; odds are weights n out of a total D.  Shannon's uncertainty of the odds is
    H = log D - (1/D) * sum n log n.  Write Z for the product of n ^ n over
    the states ([Z]).  Then log Z = D log D - D H, so a larger Z is a
    smaller uncertainty, and every comparison of Shannon uncertainties with
    the same total D is a comparison of whole numbers built from Z.
    Nothing below uses real numbers or logarithms; the translation back to
    H is the line above, and it uses only that log is increasing.  A
    reshuffle is a step given with its way back, so it never forgets.  The
    outside doesn't know the road when each pair's weight is the point's
    weight times the outside's, over the total ([does_not_know]).

    1.  Whole numbers.
      mean_beats_product        the mean of whole numbers, raised to their
                                count, is at least their product.
      gibbs_whole_numbers       Gibbs' inequality, "relative uncertainty is
                                never negative", in whole numbers.

    2.  The point and the outside.
      the_parts_are_at_least_as_uncertain_as_the_whole
                                the point's uncertainty plus the outside's
                                is at least the whole's.
      the_parts_after_are_at_least_the_whole_before
                                after a reshuffle, the parts add to at least
                                the whole's uncertainty before.
      no_reshuffle_lowers_the_parts_from_an_unknowing_start
                                from a start where the outside doesn't know
                                the road, no reshuffle lowers the point's
                                uncertainty plus the outside's.
      shut_for_sure_the_outside_carries_both
                                and if the point ends shut for sure, the
                                outside alone carries at least the point's
                                uncertainty before plus its own.

    3.  Odds that lose nothing on average.
      odds_that_lose_nothing_on_average_never_lower_the_uncertainty
                                doubly stochastic odds never lower Shannon's
                                uncertainty.
      odds_from_an_unknowing_start_cannot_lower_the_parts
                                from a start where the outside doesn't know
                                the road, they can't lower the point's
                                uncertainty plus the outside's.

    4.  When the outside already knows the road.
      when_the_outside_knows_the_parts_can_fall
                                from (open, 0) or (shut, 1), even odds, a
                                swap of (open, 0) and (shut, 0) leaves the
                                point shut for sure and the outside's odds
                                as they were: the parts fall from 2 bits to
                                1.
      swap0_reopens             that swap sends shut as the point back to
                                open, so it doesn't keep the book's rule.
      pow_S, pow_pos, pow_zero_base_pos, bernoulli_up, bernoulli_down,
      tangent, amgm_step, prodL_app, sumN_app, prodL_repeat, sumN_repeat,
      two_kinds, prodL_map_mul, prodL_map_pow_sum, prodL_flat_map,
      sumN_flat_map, sumN_map_add, prodL_swap, sumN_swap, prod_flat,
      cells_flat, prodL_flat, sumN_flat, marginals_regroup, sum_point_w,
      sum_outside_w, sumN_scale, sumN_mul_sumN, NoDup_map_on,
      NoDup_app_disj, cells_nodup, cells_complete, prodL_perm, sumN_perm,
      back_cells, reshuffle_keeps_Z, reshuffle_keeps_total,
      unknowing_start_parts_equal_whole, prodL_pos, prodL_le,
      prodL_map_pow, one_row, col_total, total_mix
                                the whole-number work under it all.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import List Arith Lia PeanoNat Permutation.
Import ListNotations.

(* ===================================================================== *)
(** * 1. The mean of whole numbers beats their product *)
(* ===================================================================== *)

Lemma pow_S : forall a n, a ^ S n = a * a ^ n.
Proof. intros. reflexivity. Qed.

Lemma pow_pos : forall a n, 0 < a -> 0 < a ^ n.
Proof. intros a n Ha. induction n; simpl; [lia | nia]. Qed.

Lemma pow_zero_base_pos : forall a n, 0 < a ^ n \/ n <> 0.
Proof. intros a [| n]; [left; simpl; lia | right; lia]. Qed.

(** Up from a: (a + t)^(n+1) is at least a^(n+1) + (n+1) a^n t. *)
Lemma bernoulli_up : forall n a t, a ^ S n + S n * a ^ n * t <= (a + t) ^ S n.
Proof.
  induction n as [| n IH]; intros a t; [simpl; lia |].
  rewrite (pow_S (a + t) (S n)).
  specialize (IH a t).
  assert (H : (a + t) * (a ^ S n + S n * a ^ n * t) <= (a + t) * (a + t) ^ S n)
    by (apply Nat.mul_le_mono_l; exact IH).
  rewrite (pow_S a (S n)) in *. rewrite (pow_S a n) in *.
  set (u := a ^ n) in *. nia.
Qed.

(** Down to x: (x + t)^(n+1) is at most x^(n+1) + (n+1) (x+t)^n t. *)
Lemma bernoulli_down : forall n x t, (x + t) ^ S n <= x ^ S n + S n * (x + t) ^ n * t.
Proof.
  induction n as [| n IH]; intros x t; [simpl; lia |].
  rewrite (pow_S (x + t) (S n)).
  specialize (IH x t).
  assert (H : (x + t) * (x + t) ^ S n <= (x + t) * (x ^ S n + S n * (x + t) ^ n * t))
    by (apply Nat.mul_le_mono_l; exact IH).
  assert (Hm : x ^ S n <= (x + t) ^ S n) by (apply Nat.pow_le_mono_l; lia).
  rewrite (pow_S x (S n)).
  rewrite (pow_S (x + t) n) in H, Hm |- *.
  set (u := (x + t) ^ n) in *. set (v := x ^ S n) in *.
  assert (Ht : t * v <= t * ((x + t) * u)) by (apply Nat.mul_le_mono_l; exact Hm).
  nia.
Qed.

(** The tangent line under a power: (n+1) A^n X <= X^(n+1) + n A^(n+1). *)
Lemma tangent : forall n X A, S n * A ^ n * X <= X ^ S n + n * A ^ S n.
Proof.
  intros n X A. destruct (Nat.le_gt_cases A X) as [Hle | Hlt].
  - destruct (Nat.le_exists_sub A X Hle) as [t [Ht _]]. subst X.
    pose proof (bernoulli_up n A t) as H.
    rewrite (Nat.add_comm t A).
    rewrite (pow_S A n) in *. set (u := A ^ n) in *. set (P := (A + t) ^ S n) in *. nia.
  - destruct (Nat.le_exists_sub X A (Nat.lt_le_incl _ _ Hlt)) as [t [Ht _]]. subst A.
    pose proof (bernoulli_down n X t) as H. rewrite (Nat.add_comm t X).
    rewrite (pow_S (X + t) n) in *. set (u := (X + t) ^ n) in *. set (P := X ^ S n) in *. nia.
Qed.

(** One more number joins the mean. *)
Lemma amgm_step : forall n w P x, n ^ n * P <= w ^ n ->
  S n ^ S n * (P * x) <= (w + x) ^ S n.
Proof.
  intros n w P x IH. destruct n as [| m].
  - simpl in *. nia.
  - remember (S m) as n eqn:Hn'.
    assert (Hn : 0 < n) by lia.
    pose proof (tangent n ((w + x) * n) (w * S n)) as T.
    rewrite !Nat.pow_mul_l in T.
    rewrite (pow_S (w + x) n), (pow_S w n), (pow_S (S n) n), (pow_S n n) in T.
    rewrite (pow_S (S n) n), (pow_S (w + x) n).
    set (s := w ^ n) in *. set (q := S n ^ n) in *. set (mm := n ^ n) in *.
    set (T0 := (w + x) ^ n) in *.
    assert (Hmm : 0 < mm) by (apply pow_pos; exact Hn).
    (* from the tangent line: (n+1) q s x <= mm (w+x) T0 *)
    assert (K : S n * q * s * x <= mm * ((w + x) * T0)).
    { apply (Nat.mul_le_mono_pos_l _ _ n Hn). nia. }
    apply (Nat.mul_le_mono_pos_l _ _ mm Hmm).
    assert (H2 : mm * (S n * q * (P * x)) = S n * q * x * (mm * P)) by ring.
    rewrite H2.
    apply Nat.le_trans with (S n * q * x * s); [apply Nat.mul_le_mono_l; exact IH |].
    nia.
Qed.

Definition prodL (l : list nat) : nat := fold_right Nat.mul 1 l.
Definition sumN (l : list nat) : nat := fold_right Nat.add 0 l.

(** The mean of whole numbers, raised to their count, is at least their
    product: (sum)^k >= k^k * product, for k numbers. *)
Theorem mean_beats_product : forall l, length l ^ length l * prodL l <= sumN l ^ length l.
Proof.
  induction l as [| x l IH]; [simpl; lia |].
  simpl length. unfold prodL, sumN in *. simpl fold_right.
  pose proof (amgm_step (length l) (fold_right Nat.add 0 l) (fold_right Nat.mul 1 l) x IH) as H.
  rewrite (Nat.mul_comm x), (Nat.add_comm x). exact H.
Qed.

Lemma prodL_app : forall l1 l2, prodL (l1 ++ l2) = prodL l1 * prodL l2.
Proof. induction l1; intros; simpl; [lia |]. unfold prodL in *. simpl. rewrite IHl1. lia. Qed.

Lemma sumN_app : forall l1 l2, sumN (l1 ++ l2) = sumN l1 + sumN l2.
Proof. induction l1; intros; simpl; [lia |]. unfold sumN in *. simpl. rewrite IHl1. lia. Qed.

Lemma prodL_repeat : forall y k, prodL (repeat y k) = y ^ k.
Proof. induction k; simpl; [reflexivity |]. unfold prodL in *. simpl. rewrite IHk. reflexivity. Qed.

Lemma sumN_repeat : forall y k, sumN (repeat y k) = k * y.
Proof. induction k; simpl; [reflexivity |]. unfold sumN in *. simpl. rewrite IHk. reflexivity. Qed.

(** Two kinds of state, with weights A and a, and the comparison odds B
    and b: (A+a)^(A+a) B^A b^a <= (B+b)^(A+a) A^A a^a.  This is Shannon's
    "relative uncertainty is never negative" for two kinds. *)
Lemma two_kinds : forall A a B b,
  (A + a) ^ (A + a) * (B ^ A * b ^ a) <= (B + b) ^ (A + a) * (A ^ A * a ^ a).
Proof.
  intros A a B b.
  destruct A as [| A'].
  - simpl. rewrite !Nat.add_0_r.
    assert (b ^ a <= (B + b) ^ a) by (apply Nat.pow_le_mono_l; lia). nia.
  - destruct a as [| a'].
    + rewrite !Nat.add_0_r. simpl (_ ^ 0).
      assert (B ^ S A' <= (B + b) ^ S A') by (apply Nat.pow_le_mono_l; lia). nia.
    + set (A := S A') in *. set (a := S a') in *.
      pose proof (mean_beats_product (repeat (B * a) A ++ repeat (b * A) a)) as M.
      rewrite app_length, !repeat_length, prodL_app, sumN_app, !prodL_repeat, !sumN_repeat in M.
      replace (A * (B * a) + a * (b * A)) with (A * a * (B + b)) in M by ring.
      rewrite !Nat.pow_mul_l in M. rewrite Nat.pow_add_r in M.
      assert (HA : 0 < A ^ a * a ^ A) by (apply Nat.mul_pos_pos; apply pow_pos; unfold A, a; lia).
      apply (Nat.mul_le_mono_pos_l _ _ (A ^ a * a ^ A) HA).
      rewrite !Nat.pow_add_r.
      rewrite !Nat.pow_add_r in M.
      nia.
Qed.

(** Many kinds, by adding one kind at a time.  For weights a_i and
    comparison odds b_i: (sum a)^(sum a) * prod b_i^a_i <=
    (sum b)^(sum a) * prod a_i^a_i. *)
Definition Zpair (l : list (nat * nat)) : nat := prodL (map (fun p => fst p ^ fst p) l).
Definition Bpair (l : list (nat * nat)) : nat := prodL (map (fun p => snd p ^ fst p) l).
Definition sumA (l : list (nat * nat)) : nat := sumN (map fst l).
Definition sumB (l : list (nat * nat)) : nat := sumN (map snd l).

Theorem gibbs_whole_numbers : forall l,
  sumA l ^ sumA l * Bpair l <= sumB l ^ sumA l * Zpair l.
Proof.
  induction l as [| [a b] l IH]; [unfold sumA, sumB, Bpair, Zpair; simpl; lia |].
  unfold sumA, sumB, Bpair, Zpair in *. simpl in *. unfold prodL, sumN in *. simpl.
  set (A := fold_right Nat.add 0 (map fst l)) in *.
  set (B := fold_right Nat.add 0 (map snd l)) in *.
  set (Pb := fold_right Nat.mul 1 (map (fun p => snd p ^ fst p) l)) in *.
  set (Pa := fold_right Nat.mul 1 (map (fun p => fst p ^ fst p) l)) in *.
  pose proof (two_kinds A a B b) as T.
  replace (a + A) with (A + a) by lia. replace (b + B) with (B + b) by lia.
  destruct A as [| A'].
  - simpl in IH. simpl. rewrite !Nat.add_0_r in IH.
    assert (Hb : b ^ a <= (B + b) ^ a) by (apply Nat.pow_le_mono_l; lia).
    replace ((B + b) ^ a * (a ^ a * Pa)) with (a ^ a * ((B + b) ^ a * Pa)) by ring.
    apply Nat.mul_le_mono_l. apply Nat.mul_le_mono; assumption.
  - assert (HA : 0 < S A' ^ S A') by (apply pow_pos; lia).
    apply (Nat.mul_le_mono_pos_l _ _ (S A' ^ S A') HA).
    apply Nat.le_trans with ((S A' + a) ^ (S A' + a) * b ^ a * (B ^ S A' * Pa)).
    + replace (S A' ^ S A' * ((S A' + a) ^ (S A' + a) * (b ^ a * Pb)))
        with ((S A' + a) ^ (S A' + a) * b ^ a * (S A' ^ S A' * Pb)) by ring.
      apply Nat.mul_le_mono_l. exact IH.
    + nia.
Qed.

(* ===================================================================== *)
(** * 2. The point and the outside *)
(* ===================================================================== *)

Inductive latch_state : Type := open_both | closed_is | closed_isnt.
Definition latch_all : list latch_state := [open_both; closed_is; closed_isnt].

Definition never_forgets {X : Type} (f : X -> X) : Prop :=
  forall x y, f x = f y -> x = y.

Section Shannon.

Variable E : Type.
Variable allE : list E.
Hypothesis allE_nodup : NoDup allE.
Hypothesis allE_complete : forall e, In e allE.

Definition cells : list (latch_state * E) := list_prod latch_all allE.

(** Weights of the whole, out of the total. *)
Definition total (n : latch_state * E -> nat) : nat := sumN (map n cells).
Definition point_w (n : latch_state * E -> nat) (s : latch_state) : nat :=
  sumN (map (fun e => n (s, e)) allE).
Definition outside_w (n : latch_state * E -> nat) (e : E) : nat :=
  sumN (map (fun s => n (s, e)) latch_all).

(** Z of a list of weights: the product of n ^ n. *)
Definition Z {A : Type} (f : A -> nat) (l : list A) : nat := prodL (map (fun x => f x ^ f x) l).

Lemma prodL_map_mul : forall {A} (f g : A -> nat) l,
  prodL (map (fun x => f x * g x) l) = prodL (map f l) * prodL (map g l).
Proof. intros A f g l. induction l; simpl; [reflexivity |]. unfold prodL in *. simpl. rewrite IHl. ring. Qed.

Lemma prodL_map_pow_sum : forall {A} (c : nat) (f : A -> nat) l,
  prodL (map (fun x => c ^ f x) l) = c ^ sumN (map f l).
Proof.
  intros A c f l. induction l; simpl; [reflexivity |]. unfold prodL, sumN in *. simpl.
  rewrite IHl, Nat.pow_add_r. reflexivity.
Qed.

Lemma prodL_flat_map : forall {A B} (g : B -> nat) (h : A -> list B) l,
  prodL (map g (flat_map h l)) = prodL (map (fun a => prodL (map g (h a))) l).
Proof.
  intros A B g h l. induction l; simpl; [reflexivity |].
  rewrite map_app, prodL_app, IHl. reflexivity.
Qed.

Lemma sumN_flat_map : forall {A B} (g : B -> nat) (h : A -> list B) l,
  sumN (map g (flat_map h l)) = sumN (map (fun a => sumN (map g (h a))) l).
Proof.
  intros A B g h l. induction l; simpl; [reflexivity |].
  rewrite map_app, sumN_app, IHl. reflexivity.
Qed.

Lemma sumN_map_add : forall {A} (f g : A -> nat) l,
  sumN (map (fun x => f x + g x) l) = sumN (map f l) + sumN (map g l).
Proof. intros A f g l. induction l; simpl; [reflexivity |]. unfold sumN in *. simpl. rewrite IHl. ring. Qed.

Lemma prodL_swap : forall {A B} (F : A -> B -> nat) (l1 : list A) (l2 : list B),
  prodL (map (fun a => prodL (map (fun b => F a b) l2)) l1) =
  prodL (map (fun b => prodL (map (fun a => F a b) l1)) l2).
Proof.
  intros A B F l1 l2. induction l1 as [| a l1 IH].
  - unfold prodL. simpl. induction l2 as [| b l2 IH2]; simpl; [reflexivity | lia].
  - change (prodL (map (fun a0 => prodL (map (fun b => F a0 b) l2)) (a :: l1)))
      with (prodL (map (fun b => F a b) l2) * prodL (map (fun a0 => prodL (map (fun b => F a0 b) l2)) l1)).
    rewrite IH, <- prodL_map_mul. reflexivity.
Qed.

Lemma sumN_swap : forall {A B} (F : A -> B -> nat) (l1 : list A) (l2 : list B),
  sumN (map (fun a => sumN (map (fun b => F a b) l2)) l1) =
  sumN (map (fun b => sumN (map (fun a => F a b) l1)) l2).
Proof.
  intros A B F l1 l2. induction l1 as [| a l1 IH].
  - unfold sumN. simpl. induction l2 as [| b l2 IH2]; simpl; [reflexivity | lia].
  - change (sumN (map (fun a0 => sumN (map (fun b => F a0 b) l2)) (a :: l1)))
      with (sumN (map (fun b => F a b) l2) + sumN (map (fun a0 => sumN (map (fun b => F a0 b) l2)) l1)).
    rewrite IH, <- sumN_map_add. reflexivity.
Qed.

Lemma prod_flat : forall {A B C} (g : A * B -> C) (L : list A) (l' : list B),
  map g (list_prod L l') = flat_map (fun s => map (fun e => g (s, e)) l') L.
Proof.
  intros A B C g L l'. induction L as [| s L IH]; simpl; [reflexivity |].
  rewrite map_app, map_map, IH. reflexivity.
Qed.

Lemma cells_flat : forall {B} (g : latch_state * E -> B),
  map g cells = flat_map (fun s => map (fun e => g (s, e)) allE) latch_all.
Proof. intros B g. apply prod_flat. Qed.

Lemma prodL_flat : forall {A} (h : A -> list nat) L,
  prodL (flat_map h L) = prodL (map (fun a => prodL (h a)) L).
Proof.
  intros A h L. induction L as [| a L IH]; simpl; [reflexivity |].
  rewrite prodL_app, IH. reflexivity.
Qed.

Lemma sumN_flat : forall {A} (h : A -> list nat) L,
  sumN (flat_map h L) = sumN (map (fun a => sumN (h a)) L).
Proof.
  intros A h L. induction L as [| a L IH]; simpl; [reflexivity |].
  rewrite sumN_app, IH. reflexivity.
Qed.

(** The two marginal products: Z(point) * Z(outside) is the product over
    the cells of (point weight * outside weight) ^ cell weight. *)
Lemma marginals_regroup : forall n,
  prodL (map (fun x => (point_w n (fst x) * outside_w n (snd x)) ^ n x) cells) =
  Z (point_w n) latch_all * Z (outside_w n) allE.
Proof.
  intro n.
  rewrite (cells_flat (fun x => (point_w n (fst x) * outside_w n (snd x)) ^ n x)).
  rewrite prodL_flat.
  transitivity (prodL (map (fun s => prodL (map (fun e => point_w n s ^ n (s, e)) allE) *
                                     prodL (map (fun e => outside_w n e ^ n (s, e)) allE)) latch_all)).
  { f_equal. apply map_ext. intro s. rewrite <- prodL_map_mul. f_equal.
    apply map_ext. intro e. simpl. apply Nat.pow_mul_l. }
  rewrite prodL_map_mul. f_equal.
  - unfold Z. f_equal. apply map_ext. intro s. rewrite prodL_map_pow_sum. reflexivity.
  - rewrite (prodL_swap (fun s e => outside_w n e ^ n (s, e))). unfold Z. f_equal.
    apply map_ext. intro e. rewrite prodL_map_pow_sum. reflexivity.
Qed.

Lemma sum_point_w : forall n, sumN (map (point_w n) latch_all) = total n.
Proof.
  intro n. unfold total. rewrite cells_flat, sumN_flat. reflexivity.
Qed.

Lemma sum_outside_w : forall n, sumN (map (outside_w n) allE) = total n.
Proof.
  intro n. unfold total, outside_w. rewrite cells_flat, sumN_flat.
  symmetry. apply (sumN_swap (fun s e => n (s, e))).
Qed.

Lemma sumN_scale : forall {B} (c : nat) (g : B -> nat) l,
  sumN (map (fun b => c * g b) l) = c * sumN (map g l).
Proof. intros B c g l. induction l; simpl; [lia |]. unfold sumN in *. simpl. rewrite IHl. ring. Qed.

Lemma sumN_mul_sumN : forall {A B} (f : A -> nat) (g : B -> nat) l1 l2,
  sumN (map (fun a => sumN (map (fun b => f a * g b) l2)) l1) = sumN (map f l1) * sumN (map g l2).
Proof.
  intros A B f g l1 l2. induction l1 as [| a l1 IH]; [reflexivity |].
  change (sumN (map (fun a0 => sumN (map (fun b => f a0 * g b) l2)) (a :: l1)))
    with (sumN (map (fun b => f a * g b) l2) + sumN (map (fun a0 => sumN (map (fun b => f a0 * g b) l2)) l1)).
  rewrite IH, sumN_scale. change (sumN (map f (a :: l1))) with (f a + sumN (map f l1)). ring.
Qed.

(** Subadditivity: the point's uncertainty plus the outside's is at
    least the whole's.  Z(point) * Z(outside) <= D^D * Z(whole). *)
Theorem the_parts_are_at_least_as_uncertain_as_the_whole : forall n,
  Z (point_w n) latch_all * Z (outside_w n) allE <= total n ^ total n * Z n cells.
Proof.
  intro n. set (D := total n).
  pose proof (gibbs_whole_numbers (map (fun x => (n x, point_w n (fst x) * outside_w n (snd x))) cells)) as G.
  unfold sumA, sumB, Bpair, Zpair in G. rewrite !map_map in G. simpl in G.
  assert (HA : sumN (map (fun x => n x) cells) = D) by reflexivity.
  assert (HB : sumN (map (fun x => point_w n (fst x) * outside_w n (snd x)) cells) = D * D).
  { rewrite (cells_flat (fun x => point_w n (fst x) * outside_w n (snd x))), sumN_flat.
    cbv beta iota delta [fst snd].
    rewrite (sumN_mul_sumN (point_w n) (outside_w n) latch_all allE).
    rewrite sum_point_w, sum_outside_w. reflexivity. }
  rewrite HA, HB in G.
  rewrite (marginals_regroup n) in G.
  rewrite Nat.pow_mul_l in G.
  assert (HD : 0 < D ^ D) by (destruct D; [simpl; lia | apply pow_pos; lia]).
  apply (Nat.mul_le_mono_pos_l _ _ (D ^ D) HD).
  unfold Z at 3. nia.
Qed.

(** A step that never forgets, given with its way back. *)
Variable G Gb : latch_state * E -> latch_state * E.
Hypothesis back_forth : forall x, Gb (G x) = x.
Hypothesis forth_back : forall y, G (Gb y) = y.

Definition after (n : latch_state * E -> nat) (y : latch_state * E) : nat := n (Gb y).

Lemma NoDup_map_on : forall {A B : Type} (f : A -> B) (l : list A),
  NoDup l -> (forall a b, In a l -> In b l -> f a = f b -> a = b) -> NoDup (map f l).
Proof.
  intros A B f l Hnd. induction Hnd as [| a l Ha Hnd IH]; intros Hinj; simpl;
    constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Hb Hbl]].
    assert (a = b) by (apply Hinj; [left; reflexivity | right; exact Hbl | symmetry; exact Hb]).
    subst. contradiction.
  - apply IH. intros x y Hx Hy. apply Hinj; right; assumption.
Qed.

Lemma NoDup_app_disj : forall {X : Type} (l1 l2 : list X),
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1 H2 Hd. induction H1 as [| x l Hx Hnd IH]; simpl; [exact H2 |].
  constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [contradiction |].
    apply (Hd x); [left; reflexivity | exact Hin].
  - apply IH. intros y Hy1 Hy2. apply (Hd y); [right; exact Hy1 | exact Hy2].
Qed.

Lemma cells_nodup : NoDup cells.
Proof.
  unfold cells, latch_all. simpl. rewrite app_nil_r.
  assert (Hm : forall s : latch_state, NoDup (map (pair s) allE)).
  { intro s. apply NoDup_map_on; [exact allE_nodup |]. intros a b _ _ H. injection H. auto. }
  assert (Hd : forall (s t : latch_state) x, s <> t -> In x (map (pair s) allE) -> ~ In x (map (pair t) allE)).
  { intros s t x Hst H1 H2. apply in_map_iff in H1, H2.
    destruct H1 as [e1 [<- _]], H2 as [e2 [He _]]. injection He. intros _ Hts. auto. }
  apply NoDup_app_disj; [apply Hm | apply NoDup_app_disj; [apply Hm | apply Hm |] |].
  - intros x H1 H2. apply (Hd closed_is closed_isnt x); [discriminate | exact H1 | exact H2].
  - intros x H1 H2. apply in_app_or in H2. destruct H2 as [H2 | H2].
    + apply (Hd open_both closed_is x); [discriminate | exact H1 | exact H2].
    + apply (Hd open_both closed_isnt x); [discriminate | exact H1 | exact H2].
Qed.

Lemma cells_complete : forall x, In x cells.
Proof. intros [s e]. unfold cells. apply in_prod; [destruct s; simpl; auto | apply allE_complete]. Qed.

Lemma prodL_perm : forall l l', Permutation l l' -> prodL l = prodL l'.
Proof. intros l l' H. induction H; unfold prodL in *; simpl in *; try rewrite IHPermutation; try lia; congruence. Qed.

Lemma sumN_perm : forall l l', Permutation l l' -> sumN l = sumN l'.
Proof. intros l l' H. induction H; unfold sumN in *; simpl in *; try rewrite IHPermutation; try lia; congruence. Qed.

Lemma back_cells : Permutation (map Gb cells) cells.
Proof.
  apply NoDup_Permutation.
  - apply NoDup_map_on; [exact cells_nodup |].
    intros a b _ _ H. rewrite <- (forth_back a), <- (forth_back b), H. reflexivity.
  - exact cells_nodup.
  - intro x. split; intros _; [apply cells_complete |].
    apply in_map_iff. exists (G x). split; [apply back_forth | apply cells_complete].
Qed.

Lemma reshuffle_keeps_Z : forall n, Z (after n) cells = Z n cells.
Proof.
  intro n. unfold Z, after. rewrite <- (map_map Gb (fun x => n x ^ n x)).
  apply prodL_perm. apply Permutation_map. exact back_cells.
Qed.

Lemma reshuffle_keeps_total : forall n, total (after n) = total n.
Proof.
  intro n. unfold total, after. rewrite <- (map_map Gb n).
  apply sumN_perm. apply Permutation_map. exact back_cells.
Qed.

(** The bookkeeping for any start, knowing or not.  The whole's
    uncertainty never changes under a reshuffle, and the parts afterward
    are at least as uncertain as the whole was before:
    H(point after) + H(outside after) >= H(whole before).  So the point's
    uncertainty can fall by at most the outside's rise plus the link the
    two had before (H(point) + H(outside) - H(whole)). *)
Theorem the_parts_after_are_at_least_the_whole_before : forall n,
  Z (point_w (after n)) latch_all * Z (outside_w (after n)) allE <= total n ^ total n * Z n cells.
Proof.
  intro n. rewrite <- reshuffle_keeps_Z, <- reshuffle_keeps_total.
  apply the_parts_are_at_least_as_uncertain_as_the_whole.
Qed.

(** The start where the outside does not know the road: the weight of each
    pair is the point's weight times the outside's, over the total. *)
Definition does_not_know (n : latch_state * E -> nat) : Prop :=
  forall s e, total n * n (s, e) = point_w n s * outside_w n e.

Lemma unknowing_start_parts_equal_whole : forall n, does_not_know n ->
  Z (point_w n) latch_all * Z (outside_w n) allE = total n ^ total n * Z n cells.
Proof.
  intros n Hk. rewrite <- marginals_regroup.
  transitivity (prodL (map (fun x => total n ^ n x * n x ^ n x) cells)).
  - f_equal. apply map_ext. intros [s e]. simpl. rewrite <- (Hk s e). apply Nat.pow_mul_l.
  - rewrite prodL_map_mul, prodL_map_pow_sum. reflexivity.
Qed.

(** The result.  From a start where the outside does not know the road,
    no reshuffle lowers the point's uncertainty plus the outside's: what
    the point loses, the outside gains, at least. *)
Theorem no_reshuffle_lowers_the_parts_from_an_unknowing_start : forall n,
  does_not_know n ->
  Z (point_w (after n)) latch_all * Z (outside_w (after n)) allE <=
  Z (point_w n) latch_all * Z (outside_w n) allE.
Proof.
  intros n Hk. rewrite (unknowing_start_parts_equal_whole n Hk).
  rewrite <- reshuffle_keeps_Z, <- reshuffle_keeps_total.
  apply the_parts_are_at_least_as_uncertain_as_the_whole.
Qed.

(** Shut for sure afterwards: the outside alone then carries at least the
    point's uncertainty before plus its own (D^D Z(outside after) <=
    Z(point before) Z(outside before), that is, H(outside after) >=
    H(point before) + H(outside before)). *)
Corollary shut_for_sure_the_outside_carries_both : forall n c,
  does_not_know n -> (forall y, 0 < after n y -> fst y = c) ->
  total n ^ total n * Z (outside_w (after n)) allE <=
  Z (point_w n) latch_all * Z (outside_w n) allE.
Proof.
  intros n c Hk Hc.
  assert (Hz : forall s, s <> c -> point_w (after n) s = 0).
  { intros s Hs. unfold point_w.
    assert (H0 : forall e, after n (s, e) = 0).
    { intro e. destruct (after n (s, e)) eqn:Ea; [reflexivity |].
      exfalso. apply Hs. apply (Hc (s, e)). rewrite Ea. lia. }
    clear - H0. induction allE as [| e l IH]; [reflexivity |].
    unfold sumN in *. simpl. rewrite H0. exact IH. }
  pose proof (sum_point_w (after n)) as Hsum. rewrite reshuffle_keeps_total in Hsum.
  assert (HZ : Z (point_w (after n)) latch_all = total n ^ total n).
  { unfold sumN, latch_all in Hsum. simpl in Hsum.
    unfold Z, latch_all, prodL. simpl.
    assert (Hc3 : c = open_both \/ c = closed_is \/ c = closed_isnt) by (destruct c; auto).
    destruct Hc3 as [Hc3 | [Hc3 | Hc3]]; subst c.
    - rewrite (Hz closed_is), (Hz closed_isnt) in * by discriminate. simpl.
      replace (point_w (after n) open_both) with (total n) by lia. ring.
    - rewrite (Hz open_both), (Hz closed_isnt) in * by discriminate. simpl.
      replace (point_w (after n) closed_is) with (total n) by lia. ring.
    - rewrite (Hz open_both), (Hz closed_is) in * by discriminate. simpl.
      replace (point_w (after n) closed_isnt) with (total n) by lia. ring. }
  rewrite <- HZ. apply no_reshuffle_lowers_the_parts_from_an_unknowing_start. exact Hk.
Qed.

End Shannon.

(* ===================================================================== *)
(** * 3. Odds that lose nothing on average *)
(* ===================================================================== *)

(** The step is a matter of odds: M y x is the weight going from state x to
    state y, out of N.  Every state sends out all of its weight (column sums
    N) and every state receives exactly N (row sums N): nothing is lost on
    average.  Weights p out of D become mix y = sum over x of M y x * p x,
    out of N * D. *)
Lemma prodL_pos : forall l, (forall x, In x l -> 0 < x) -> 0 < prodL l.
Proof.
  induction l as [| a l IH]; intros H; [unfold prodL; simpl; lia |].
  unfold prodL in *. simpl. apply Nat.mul_pos_pos; [apply H; left; reflexivity |].
  apply IH. intros; apply H; right; auto.
Qed.

Lemma prodL_le : forall {A} (f g : A -> nat) l, (forall x, In x l -> f x <= g x) ->
  prodL (map f l) <= prodL (map g l).
Proof.
  intros A f g l H. induction l as [| a l IH]; [unfold prodL; simpl; lia |].
  unfold prodL in *. simpl. apply Nat.mul_le_mono; [apply H; left; reflexivity |].
  apply IH. intros; apply H; right; auto.
Qed.

Lemma prodL_map_pow : forall {A} (f : A -> nat) k l,
  prodL (map (fun x => f x ^ k) l) = prodL (map f l) ^ k.
Proof.
  intros A f k l. induction l as [| a l IH]; simpl; [unfold prodL; simpl; rewrite Nat.pow_1_l; reflexivity |].
  unfold prodL in *. simpl. rewrite IH, Nat.pow_mul_l. reflexivity.
Qed.

Section Mixing.

Variable E : Type.
Variable allE : list E.
Hypothesis allE_nodup : NoDup allE.
Hypothesis allE_complete : forall e, In e allE.

Variable M : latch_state * E -> latch_state * E -> nat.
Variable N : nat.
Hypothesis receives : forall y, sumN (map (fun x => M y x) (cells E allE)) = N.
Hypothesis sends : forall x, sumN (map (fun y => M y x) (cells E allE)) = N.

Definition mix (p : latch_state * E -> nat) (y : latch_state * E) : nat :=
  sumN (map (fun x => M y x * p x) (cells E allE)).

Lemma one_row : forall p y,
  mix p y ^ mix p y <= N ^ mix p y * prodL (map (fun x => p x ^ (M y x * p x)) (cells E allE)).
Proof.
  intros p y.
  pose proof (gibbs_whole_numbers (map (fun x => (M y x * p x, M y x)) (cells E allE))) as G.
  unfold sumA, sumB, Bpair, Zpair in G. rewrite !map_map in G. simpl in G.
  fold (mix p y) in G. rewrite (receives y) in G.
  assert (Hsplit : prodL (map (fun x => (M y x * p x) ^ (M y x * p x)) (cells E allE)) =
                   prodL (map (fun x => M y x ^ (M y x * p x)) (cells E allE)) *
                   prodL (map (fun x => p x ^ (M y x * p x)) (cells E allE))).
  { rewrite <- prodL_map_mul. f_equal. apply map_ext. intro x. apply Nat.pow_mul_l. }
  rewrite Hsplit in G.
  set (Bm := prodL (map (fun x => M y x ^ (M y x * p x)) (cells E allE))) in *.
  assert (HB : 0 < Bm).
  { unfold Bm. apply prodL_pos. intros z Hz. apply in_map_iff in Hz.
    destruct Hz as [x [<- _]]. destruct (M y x) eqn:Em; [simpl; lia | apply pow_pos; lia]. }
  apply (Nat.mul_le_mono_pos_r _ _ Bm HB). nia.
Qed.

Lemma col_total : forall p x, sumN (map (fun y => M y x * p x) (cells E allE)) = N * p x.
Proof.
  intros p x.
  transitivity (sumN (map (fun y => p x * M y x) (cells E allE))); [f_equal; apply map_ext; intro; ring |].
  transitivity (p x * sumN (map (fun y => M y x) (cells E allE)));
    [exact (sumN_scale (p x) (fun y => M y x) (cells E allE)) |].
  rewrite sends. ring.
Qed.

Lemma total_mix : forall p, total E allE (mix p) = N * total E allE p.
Proof.
  intro p. unfold total.
  transitivity (sumN (map (fun y => sumN (map (fun x => M y x * p x) (cells E allE))) (cells E allE)));
    [reflexivity |].
  transitivity (sumN (map (fun x => sumN (map (fun y => M y x * p x) (cells E allE))) (cells E allE)));
    [exact (sumN_swap (fun y x => M y x * p x) (cells E allE) (cells E allE)) |].
  transitivity (sumN (map (fun x => N * p x) (cells E allE)));
    [f_equal; apply map_ext; intro x; apply col_total |].
  exact (sumN_scale N p (cells E allE)).
Qed.

(** Mixing never lowers Shannon's uncertainty: Z(after) <= N^(N D) Z(before)^N,
    that is, H(after) >= H(before). *)
Theorem odds_that_lose_nothing_on_average_never_lower_the_uncertainty : forall p,
  Z (mix p) (cells E allE) <= N ^ (N * total E allE p) * Z p (cells E allE) ^ N.
Proof.
  intro p. unfold Z at 1.
  eapply Nat.le_trans.
  { apply (prodL_le (fun y => mix p y ^ mix p y)
            (fun y => N ^ mix p y * prodL (map (fun x => p x ^ (M y x * p x)) (cells E allE)))).
    intros y _. apply one_row. }
  rewrite prodL_map_mul.
  rewrite (prodL_map_pow_sum N (mix p)).
  change (sumN (map (mix p) (cells E allE))) with (total E allE (mix p)). rewrite total_mix.
  apply Nat.mul_le_mono_l. apply Nat.eq_le_incl.
  transitivity (prodL (map (fun x => prodL (map (fun y => p x ^ (M y x * p x)) (cells E allE))) (cells E allE)));
    [exact (prodL_swap (fun y x => p x ^ (M y x * p x)) (cells E allE) (cells E allE)) |].
  unfold Z. rewrite <- prodL_map_pow. f_equal. apply map_ext. intro x.
  transitivity (p x ^ sumN (map (fun y => M y x * p x) (cells E allE)));
    [exact (prodL_map_pow_sum (p x) (fun y => M y x * p x) (cells E allE)) |].
  rewrite col_total, (Nat.mul_comm N (p x)). apply Nat.pow_mul_r.
Qed.

(** The result with odds.  From a start where the outside does not know the
    road, odds that lose nothing on average cannot lower the point's
    uncertainty plus the outside's.  In whole numbers:
    Z(point after) * Z(outside after) <= N^(2 N D) * (Z(point) * Z(outside))^N,
    which is H(point after) + H(outside after) >= H(point) + H(outside). *)
Theorem odds_from_an_unknowing_start_cannot_lower_the_parts : forall p,
  does_not_know E allE p ->
  Z (point_w E allE (mix p)) latch_all * Z (outside_w E (mix p)) allE <=
  N ^ (2 * (N * total E allE p)) *
  (Z (point_w E allE p) latch_all * Z (outside_w E p) allE) ^ N.
Proof.
  intros p Hk.
  rewrite (unknowing_start_parts_equal_whole E allE p Hk).
  eapply Nat.le_trans; [apply (the_parts_are_at_least_as_uncertain_as_the_whole E allE) |].
  rewrite total_mix.
  set (D := total E allE p).
  eapply Nat.le_trans.
  { apply Nat.mul_le_mono_l. apply odds_that_lose_nothing_on_average_never_lower_the_uncertainty. }
  fold D.
  rewrite Nat.pow_mul_l, (Nat.pow_mul_l (D ^ D)), <- Nat.pow_mul_r.
  replace (2 * (N * D)) with (N * D + N * D) by lia. rewrite Nat.pow_add_r.
  replace (D * N) with (N * D) by lia.
  apply Nat.eq_le_incl. ring.
Qed.

End Mixing.

(** The counterexample when the outside already knows the road.  The
    outside is a bit.  The world is (open, 0) or (shut, 1), even odds.
    The reshuffle swaps (open, 0) and (shut, 0).  Afterwards the point is
    shut for sure and the outside's odds are what they were: the parts'
    uncertainty went from 2 bits to 1.  In Z terms 4 > 1. *)
Definition known (x : latch_state * bool) : nat :=
  match x with (open_both, false) => 1 | (closed_is, true) => 1 | _ => 0 end.

Definition swap0 (x : latch_state * bool) : latch_state * bool :=
  match x with
  | (open_both, false) => (closed_is, false)
  | (closed_is, false) => (open_both, false)
  | _ => x
  end.

Theorem when_the_outside_knows_the_parts_can_fall :
  (forall x, swap0 (swap0 x) = x) /\
  ~ does_not_know bool [false; true] known /\
  Z (point_w bool [false; true] known) latch_all * Z (outside_w bool known) [false; true] = 1 /\
  Z (point_w bool [false; true] (after bool swap0 known)) latch_all *
    Z (outside_w bool (after bool swap0 known)) [false; true] = 4 /\
  map (outside_w bool (after bool swap0 known)) [false; true] =
    map (outside_w bool known) [false; true].
Proof.
  split; [intros [[] []]; reflexivity |]. split.
  - intro H. specialize (H open_both false). vm_compute in H. discriminate.
  - repeat split; vm_compute; reflexivity.
Qed.

(** * The swap above doesn't keep the rule

    It sends shut as the point back to open. *)

Theorem swap0_reopens :
  swap0 (closed_is, false) = (open_both, false).
Proof. reflexivity. Qed.

(** * Every result, checked *)
Print Assumptions pow_S.
Print Assumptions pow_pos.
Print Assumptions pow_zero_base_pos.
Print Assumptions bernoulli_up.
Print Assumptions bernoulli_down.
Print Assumptions tangent.
Print Assumptions amgm_step.
Print Assumptions mean_beats_product.
Print Assumptions prodL_app.
Print Assumptions sumN_app.
Print Assumptions prodL_repeat.
Print Assumptions sumN_repeat.
Print Assumptions two_kinds.
Print Assumptions gibbs_whole_numbers.
Print Assumptions prodL_map_mul.
Print Assumptions prodL_map_pow_sum.
Print Assumptions prodL_flat_map.
Print Assumptions sumN_flat_map.
Print Assumptions sumN_map_add.
Print Assumptions prodL_swap.
Print Assumptions sumN_swap.
Print Assumptions prod_flat.
Print Assumptions cells_flat.
Print Assumptions prodL_flat.
Print Assumptions sumN_flat.
Print Assumptions marginals_regroup.
Print Assumptions sum_point_w.
Print Assumptions sum_outside_w.
Print Assumptions sumN_scale.
Print Assumptions sumN_mul_sumN.
Print Assumptions the_parts_are_at_least_as_uncertain_as_the_whole.
Print Assumptions NoDup_map_on.
Print Assumptions NoDup_app_disj.
Print Assumptions cells_nodup.
Print Assumptions cells_complete.
Print Assumptions prodL_perm.
Print Assumptions sumN_perm.
Print Assumptions back_cells.
Print Assumptions reshuffle_keeps_Z.
Print Assumptions reshuffle_keeps_total.
Print Assumptions the_parts_after_are_at_least_the_whole_before.
Print Assumptions unknowing_start_parts_equal_whole.
Print Assumptions no_reshuffle_lowers_the_parts_from_an_unknowing_start.
Print Assumptions shut_for_sure_the_outside_carries_both.
Print Assumptions prodL_pos.
Print Assumptions prodL_le.
Print Assumptions prodL_map_pow.
Print Assumptions one_row.
Print Assumptions col_total.
Print Assumptions total_mix.
Print Assumptions odds_that_lose_nothing_on_average_never_lower_the_uncertainty.
Print Assumptions odds_from_an_unknowing_start_cannot_lower_the_parts.
Print Assumptions when_the_outside_knows_the_parts_can_fall.
Print Assumptions swap0_reopens.
