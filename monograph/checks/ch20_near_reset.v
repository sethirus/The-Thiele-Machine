(* SCOPE NOTE: standalone proof scope. For Claim 73d this file checks only
   the arithmetic of a nearly exact reset of a fair bit, in the standard
   library's real numbers; that baths with larger energy ranges can make the
   error small is Reeb and Wolf's, cited on the page, and the heat floor itself
   is Claim 73. *)
(* Chapter twenty: a nearly exact reset of a fair bit.

   A fair bit carries ln 2 of uncertainty.  Reset it with error e: afterwards
   it reads the wrong way with chance e, and its uncertainty is
       H(e) = - e ln e - (1 - e) ln (1 - e).
   The uncertainty removed is ln 2 - H(e), and the heat floor of Claim 73 for
   that reset is kT (ln 2 - H(e)).

     near_reset_erases_less_than_a_bit   for 0 < e < 1,
                                         ln 2 - (2 sqrt e + e) <= ln 2 - H(e) < ln 2
     near_reset_floor_tends_to_kT_ln2    for kT > 0, kT (ln 2 - H(e)) tends to
                                         kT ln 2 as e tends to 0 from above

   The two estimates behind them come from ln x <= x - 1:
   - e ln e = 2 e ln (1 / sqrt e) <= 2 sqrt e, and
   - (1 - e) ln (1 - e) = (1 - e) ln (1 / (1 - e)) <= e. *)

From Coq Require Import Reals Lra.
Open Scope R_scope.

Module NearReset.

Definition H2 (e : R) : R := - (e * ln e) - (1 - e) * ln (1 - e).
Definition removed (e : R) : R := ln 2 - H2 e.

Lemma ln_le_sub1 x : 0 < x -> ln x <= x - 1.
Proof. intros H. pose proof (exp_ineq1_le (ln x)) as E. rewrite exp_ln in E by exact H. lra. Qed.

Lemma ln_neg x : 0 < x < 1 -> ln x < 0.
Proof. intros H. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Lemma first_term e : 0 < e < 1 -> 0 < - (e * ln e) <= 2 * sqrt e.
Proof.
  intros H. pose proof (ln_neg e H) as N.
  assert (S : 0 < sqrt e) by (apply sqrt_lt_R0; lra).
  assert (SS : sqrt e * sqrt e = e) by (apply sqrt_sqrt; lra).
  assert (L : ln e = 2 * ln (sqrt e)) by (rewrite <- SS at 1; rewrite ln_mult by lra; ring).
  assert (I : ln (/ sqrt e) <= / sqrt e - 1) by (apply ln_le_sub1, Rinv_0_lt_compat, S).
  rewrite ln_Rinv in I by exact S.
  split; [nra|].
  (* - e ln e = 2 e (- ln sqrt e) <= 2 e (/ sqrt e - 1) <= 2 e / sqrt e = 2 sqrt e *)
  assert (E : e * / sqrt e = sqrt e) by (rewrite <- SS at 1; field; lra).
  rewrite L. nra.
Qed.

Lemma second_term e : 0 < e < 1 -> 0 < - ((1 - e) * ln (1 - e)) <= e.
Proof.
  intros H. pose proof (ln_neg (1 - e) ltac:(lra)) as N.
  assert (I : ln (/ (1 - e)) <= / (1 - e) - 1) by (apply ln_le_sub1, Rinv_0_lt_compat; lra).
  rewrite ln_Rinv in I by lra.
  split; [nra|].
  assert (E : (1 - e) * (/ (1 - e) - 1) = e) by (field; lra).
  nra.
Qed.

Theorem near_reset_erases_less_than_a_bit e : 0 < e < 1 ->
  ln 2 - (2 * sqrt e + e) <= removed e < ln 2.
Proof.
  intros H. pose proof (first_term e H). pose proof (second_term e H).
  unfold removed, H2. lra.
Qed.

Theorem near_reset_floor_tends_to_kT_ln2 kT : 0 < kT ->
  forall eps, 0 < eps -> exists eta, 0 < eta /\
  forall e, 0 < e < eta -> Rabs (kT * removed e - kT * ln 2) < eps.
Proof.
  intros K eps Heps. set (d := eps / kT / 3).
  assert (D : 0 < d) by (unfold d; apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat|]; lra).
  exists (Rmin 1 (Rmin d (d * d))). split.
  { apply Rmin_pos; [lra|apply Rmin_pos; nra]. }
  intros e [E0 E1].
  assert (Ea : e < 1) by (eapply Rlt_le_trans; [exact E1|apply Rmin_l]).
  assert (Eb : e < d) by (eapply Rlt_le_trans; [exact E1|];
    eapply Rle_trans; [apply Rmin_r|apply Rmin_l]).
  assert (Ec : e < d * d) by (eapply Rlt_le_trans; [exact E1|];
    eapply Rle_trans; [apply Rmin_r|apply Rmin_r]).
  assert (Sq : sqrt e < d).
  { rewrite <- (sqrt_square d) by lra. apply sqrt_lt_1; nra. }
  destruct (near_reset_erases_less_than_a_bit e (conj E0 Ea)) as [L U].
  rewrite Rabs_left by nra.
  assert (Ed : kT * (3 * d) = eps) by (unfold d; field; lra).
  nra.
Qed.

End NearReset.

Print Assumptions NearReset.near_reset_erases_less_than_a_bit.
Print Assumptions NearReset.near_reset_floor_tends_to_kT_ln2.

(* A bath bit of energies 0 and h*kT in thermal equilibrium. On a
   swap the memory inherits exactly its chance of occupying the high level. *)
Module ThermalSwap.
Local Open Scope R_scope.
Definition error h := / (1 + exp h).
Theorem swap_error h : 0 < h ->
    exp (-h) / (exp 0 + exp (-h)) = error h /\
    0 < error h <= / (2+h).
Proof.
  intro hp. unfold error. pose proof (exp_pos h).
  split.
  - rewrite exp_0, exp_Ropp. field; lra.
  - split; [apply Rinv_0_lt_compat; lra|].
    apply Rinv_le_contravar; [lra|]. pose proof (exp_ineq1_le h). lra.
Qed.

Theorem arbitrarily_small eps : 0 < eps ->
    exists h, 0 < h /\ forall x, h <= x -> 0 < error x < eps.
Proof.
  intro he. pose proof (Rinv_0_lt_compat eps he) as pos.
  exists (/eps). split; [exact pos|].
  intros x hx. destruct (proj2 (swap_error x ltac:(lra))) as [lo hi].
  split; [exact lo|]. apply Rle_lt_trans with (/ (2+x)); [exact hi|].
  apply Rlt_le_trans with (/ (/eps)).
  - apply Rinv_lt_contravar; nra.
  - rewrite Rinv_inv; lra.
Qed.
End ThermalSwap.
Print Assumptions ThermalSwap.arbitrarily_small.
