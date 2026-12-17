(* SCOPE NOTE: standalone proof scope. This proof starts with HeatFloorProof's Gibbs bath,
   additive energy and a probability distribution. The heat inequality and
   the correlated counterexample have no transition price as a premise. *)
(** A finite classical cycle, with the work receiver inside the accounting.
    Energies at the endpoints add, with the same levels at both ends.
    Only the bath starts thermal. Entropies are in nats. *)
From Coq Require Import Reals List Lra.
Require Import ch20_heat_floor_proof.
Import ListNotations HeatFloorProof.
Open Scope R_scope.

Section Cycle.
Context {A Rcv B : Type}.
Variable la : list A.
Variable lr : list Rcv.
Variable lb : list B.
Variable k T : R.
Variable engine : A -> R.
Variable load : Rcv -> R.
Variable levels : B -> R.
Variable initial : A * Rcv -> R.
Variable step : (A * Rcv) * B -> (A * Rcv) * B -> R.
Let local := list_prod la lr.
Let all := list_prod local lb.
Let bath := gibbs lb (k*T) levels.
Let last := HeatFloorProof.apply all step (prod_dist initial bath).
Let final := margL lb last.
Let hot := margR local last.
Definition motor p := margL lr (A:=A) p.
Definition weight p := margR la (B:=Rcv) p.
Definition shared p := H la (motor p) + H lr (weight p) - H local p.
Definition gain := mean_energy lr load (weight final) -
                   mean_energy lr load (weight initial).

Hypothesis kp : 0 < k.
Hypothesis tp : 0 < T.
Hypothesis bath_present : lb <> [].
Hypothesis starts : distribution local initial.
Hypothesis law : doubly_stochastic all step.
Hypothesis cyclic : forall x, In x la -> motor final x = motor initial x.
Hypothesis balance :
  mean_energy la engine (motor final) + mean_energy lr load (weight final) +
  mean_energy lb levels hot =
  mean_energy la engine (motor initial) + mean_energy lr load (weight initial) +
  mean_energy lb levels bath.

Lemma delivered : gain = mean_energy lb levels bath - mean_energy lb levels hot.
Proof.
  assert (eq : mean_energy la engine (motor final) =
               mean_energy la engine (motor initial)).
  { unfold mean_energy. apply sum_ext. intros x hx. now rewrite cyclic. }
  unfold gain. lra.
Qed.

Theorem cycle_budget :
  gain <= k*T*(H lr (weight final) - H lr (weight initial)
               + shared initial - shared final).
Proof.
  pose proof (heat_floor_doubly_stochastic local lb k T levels initial step
              kp tp bath_present starts law) as floor.
  change (k*T*(H local initial - H local final) <=
          mean_energy lb levels hot - mean_energy lb levels bath) in floor.
  rewrite delivered. unfold shared. rewrite (H_ext la _ _ cyclic). lra.
Qed.

Lemma final_information : 0 <= shared final.
Proof.
  assert (D : distribution all last).
  { apply apply_distribution; [exact law|].
    apply prod_distribution; [exact starts|apply gibbs_distribution, bath_present]. }
  assert (M : distribution local final).
  { destruct D as [N S]. split.
    - intros a ha. apply sum_nonneg. intros b hb. apply N, in_prod_iff. auto.
    - unfold final, margL. now rewrite <- sum_prod. }
  unfold shared, motor, weight, local in *. pose proof (subadditivity la lr final M).
  lra.
Qed.

Theorem independent_start (p : A -> R) (q : Rcv -> R) :
  distribution la p -> distribution lr q -> initial = prod_dist p q ->
  gain <= k*T*(H lr (weight final) - H lr (weight initial)).
Proof.
  intros P Q EQ.
  assert (I : shared initial = 0).
  { unfold shared, motor, weight, local. rewrite EQ, (H_prod la lr p q P Q).
    assert (L : H la (margL lr (prod_dist p q)) = H la p).
    { apply H_ext. intros x _. unfold margL, prod_dist. simpl.
      rewrite sum_scale_l, (proj2 Q). ring. }
    assert (Rr : H lr (margR la (prod_dist p q)) = H lr q).
    { apply H_ext. intros x _. unfold margR, prod_dist. simpl.
      rewrite sum_scale_r, (proj2 P). ring. }
    lra. }
  pose proof cycle_budget. pose proof final_information.
  pose proof (Rmult_lt_0_compat _ _ kp tp). nra.
Qed.

Corollary no_work (p : A -> R) (q : Rcv -> R) :
  distribution la p -> distribution lr q -> initial = prod_dist p q ->
  H lr (weight final) <= H lr (weight initial) -> gain <= 0.
Proof.
  intros P Q E h. pose proof (independent_start p q P Q E).
  pose proof (Rmult_lt_0_compat _ _ kp tp). nra.
Qed.
End Cycle.

Print Assumptions cycle_budget.
Print Assumptions final_information.
Print Assumptions independent_start.
Print Assumptions no_work.

(** A receiver can gain energy at constant entropy if it consumes a
    correlation. Swap the receiver with the bath only when the engine
    is false. The engine has two states at the same energy. *)
Module Correlated.
Definition two := [false;true].
Definition joint := list_prod two two.
Definition E (x : bool) := if x then ln 2 else 0.
Definition start (z : bool * bool) : R :=
  match z with
  | (false,false) => 3/5
  | (true,true) => 2/5
  | _ => 0
  end.
Definition gate (z : (bool * bool) * bool) :=
  let '((a,r),b) := z in if a then z else ((a,b),r).
Definition energy (z : (bool * bool) * bool) := E (snd (fst z)) + E (snd z).
Lemma conserve z : gate (gate z) = z /\ energy (gate z) = energy z.
Proof. destruct z as [[[] r] b]; unfold energy; simpl; split; try reflexivity; apply Rplus_comm. Qed.

Lemma bath_prob b : gibbs two 1 E b = if b then 1/3 else 2/3.
Proof.
  destruct b; unfold gibbs, partition, boltzmann, two, E; simpl;
  replace (- 0 / 1) with 0 by field;
  replace (- ln 2 / 1) with (- ln 2) by field;
  rewrite exp_0, exp_Ropp, exp_ln by lra; field.
Qed.

Definition out z := prod_dist start (gibbs two 1 E) (gate z).
Definition finish := margL two out.
Lemma starts : distribution joint start.
Proof.
  split.
  - intros [[] []] _; simpl; unfold start; lra.
  - simpl; field.
Qed.

Lemma swap_mass a r :
  finish (a,r) = if a then (if r then 2/5 else 0)
                 else (if r then 1/5 else 2/5).
Proof.
  destruct a,r; unfold finish, margL, out, prod_dist, two; simpl;
    fold two; rewrite !bath_prob; field.
Qed.

Theorem use_correlation :
  (forall a, margL two finish a = margL two start a) /\
  H two (margR two finish) = H two (margR two start) /\
  mean_energy two E (margR two finish) - mean_energy two E (margR two start) =
    ln 2 / 5 /\ 0 < ln 2 / 5.
Proof.
  assert (flip : forall r, margR two finish r = margR two start (negb r)).
  { intros []; unfold margR, two; simpl; rewrite !swap_mass; simpl; field. }
  split.
  - intros []; unfold margL, two; simpl; rewrite !swap_mass; simpl; field.
  - split.
    + unfold H. cbn [two sum]. rewrite !flip. simpl. ring.
    + split.
      * unfold mean_energy. cbn [two sum]. rewrite !flip. unfold E, margR, two; simpl. field.
      * assert (0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra). lra.
Qed.
End Correlated.

Print Assumptions Correlated.conserve.
Print Assumptions Correlated.starts.
Print Assumptions Correlated.use_correlation.
