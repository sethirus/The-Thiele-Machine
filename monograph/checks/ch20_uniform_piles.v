(* SCOPE NOTE: standalone proof scope. The counting inequality takes a list of pile sizes and includes empty piles. *)
(** The second floor in the proposition on a permanent raise from an even spread.
    Each landing place has one entry in sizes, including those with zero mass. *)
From Coq Require Import List Reals Psatz Lia.
Import ListNotations.
Open Scope R_scope.

Lemma ln_two_pos : 0 < ln 2.
Proof. pose proof (ln_increasing 1 2 ltac:(lra) ltac:(lra)); rewrite ln_1 in H; lra. Qed.

Lemma pile_bound n : 2 * (INR n - 1) * ln 2 <= INR n * ln (INR n).
Proof.
  pose proof ln_two_pos as T. destruct n as [|[|[|[|j]]]].
  - simpl. lra.
  - simpl. rewrite ln_1. lra.
  - replace (INR 2) with 2 by (simpl; ring). lra.
  - replace (INR 3) with 3 by (simpl; ring).
    pose proof (ln_increasing (2^4) (3^3) ltac:(simpl; lra) ltac:(simpl; lra)) as H.
    rewrite !ln_pow in H by lra. simpl in H. lra.
  - set (v := INR (S (S (S (S j))))).
    assert (V : 4 <= v) by (replace 4 with (INR 4) by (simpl; ring); apply le_INR; lia).
    assert (L : 2 * ln 2 <= ln v).
    { replace (2*ln 2) with (ln (2*2)) by (rewrite ln_mult by lra; ring).
      destruct (Req_dec (2*2) v) as [->|N]; [lra|]. left. apply ln_increasing; lra. }
    nra.
Qed.

Fixpoint mass (sizes : list nat) : nat :=
  match sizes with [] => O | s::ss => (s + mass ss)%nat end.
Definition term (p : R) := if Rlt_dec 0 p then -p * ln p / ln 2 else 0.
Fixpoint after_entropy (total : R) (sizes : list nat) : R :=
  match sizes with [] => 0 | s::ss => term (INR s / total) + after_entropy total ss end.

Lemma one_pile total s : 0 < total ->
  INR s * ln total - total * ln 2 * term (INR s / total) = INR s * ln (INR s).
Proof.
  intro T. pose proof ln_two_pos as L. unfold term.
  destruct s as [|s].
  - simpl. destruct (Rlt_dec _ _); field; lra.
  - assert (Spos : 0 < INR (S s)) by (apply lt_0_INR; lia).
    destruct (Rlt_dec _ _) as [_|N]; [|exfalso; apply N; apply Rdiv_lt_0_compat; assumption].
    unfold Rdiv; rewrite ln_mult by (auto using Rinv_0_lt_compat); rewrite ln_Rinv by assumption. field; lra.
Qed.

Lemma sum_piles total sizes : 0 < total ->
  2 * (INR (mass sizes) - INR (length sizes)) * ln 2 <=
  INR (mass sizes) * ln total - total * ln 2 * after_entropy total sizes.
Proof.
  intro T. induction sizes as [|s ss IH]; [simpl; lra|].
  cbn [mass length after_entropy]. rewrite plus_INR, S_INR.
  pose proof (one_pile total s T). pose proof (pile_bound s). nra.
Qed.

Theorem uniform_second_floor sizes k :
  mass sizes = (length sizes + k)%nat -> (0 < mass sizes)%nat ->
  2 * INR k / INR (mass sizes) <=
  ln (INR (mass sizes)) / ln 2 - after_entropy (INR (mass sizes)) sizes.
Proof.
  intros E N. set (total := INR (mass sizes)).
  assert (T : 0 < total) by (apply lt_0_INR; exact N).
  assert (D : total = INR (length sizes) + INR k) by (unfold total; rewrite E, plus_INR; reflexivity).
  pose proof (sum_piles total sizes T) as H. fold total in H.
  pose proof ln_two_pos as L.
  apply (Rmult_le_reg_r (total * ln 2)); [nra|].
  replace (2 * INR k / total * (total * ln 2)) with (2 * INR k * ln 2) by (field; lra).
  replace ((ln total / ln 2 - after_entropy total sizes) * (total * ln 2))
    with (total * ln total - total * ln 2 * after_entropy total sizes) by (field; lra).
  nra.
Qed.

Section Landings.
Variable A : Type.
Variable eq_dec : forall x y : A, {x=y}+{x<>y}.
Definition sizes (targets outputs : list A) :=
  map (count_occ eq_dec outputs) targets.
Lemma add_landing targets outputs x : NoDup targets ->
  mass (sizes targets (x::outputs)) =
  ((if in_dec eq_dec x targets then 1 else 0) + mass (sizes targets outputs))%nat.
Proof.
  intro ND. induction ND as [|a ts N ND IH]; simpl; auto.
  unfold sizes in *. cbn [map mass count_occ] in *.
  destruct (eq_dec x a) as [E|E], (eq_dec a x) as [F|F]; try congruence.
  - subst x. destruct (in_dec eq_dec a ts); [contradiction|]. lia.
  - destruct (in_dec eq_dec x ts); lia.
Qed.
Lemma total_landings targets outputs : NoDup targets -> incl outputs targets ->
  mass (sizes targets outputs) = length outputs.
Proof.
  intro ND. induction outputs as [|x xs IH]; intro sub.
  - clear sub ND. induction targets; simpl; auto.
  - rewrite add_landing by assumption. destruct (in_dec eq_dec x targets) as [I|N].
    + simpl. rewrite IH; [reflexivity|]. intros y Y. apply sub; right; assumption.
    + exfalso. apply N,sub; left; reflexivity.
Qed.
Theorem uniform_map_second_floor targets starts (f : A -> A) k :
  NoDup targets -> incl (map f starts) targets ->
  length starts = (length targets + k)%nat -> (0 < length starts)%nat ->
  2 * INR k / INR (length starts) <= ln (INR (length starts)) / ln 2 -
    after_entropy (INR (length starts)) (sizes targets (map f starts)).
Proof.
  intros ND sub E positive.
  pose proof (total_landings _ _ ND sub) as total. rewrite map_length in total.
  rewrite <- total. apply uniform_second_floor.
  - unfold sizes at 2. rewrite map_length,total. exact E.
  - lia.
Qed.
End Landings.
Print Assumptions uniform_map_second_floor.
