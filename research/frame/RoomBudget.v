(* The reserve is due even on the walk of length zero. *)
From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Section Walks.
Context {X : Type} (edge : X -> R -> X -> Prop) (hold : X -> R).

Inductive demand : X -> R -> Prop :=
| stop s : demand s (hold s)
| move s c t d : edge s c t -> demand t d -> demand s (c+d).

Definition covers (P : X -> R) :=
  (forall s, hold s <= P s) /\
  (forall s c t, edge s c t -> c + P t <= P s).

Theorem walk_bound P (H : covers P) s d (w : demand s d) : d <= P s.
Proof.
  destruct H as [last next]. induction w as [s | s c t d e w IH].
  - apply last.
  - specialize (next s c t e). lra.
Qed.

Theorem least_allowance :
  (forall s, bound (demand s)) <->
  exists P, covers P /\ (forall s, is_lub (demand s) (P s)) /\
            (forall Q, covers Q -> forall s, P s <= Q s).
Proof.
  split.
  - intro finite.
    pose (sup := fun s => completeness (demand s) (finite s) (ex_intro _ _ (stop s))).
    pose (P := fun s => proj1_sig (sup s)).
    assert (lub : forall s, is_lub (demand s) (P s)) by
      (intro s; exact (proj2_sig (sup s))).
    exists P. split.
    + split.
      * intro s. apply (proj1 (lub s)). constructor.
      * intros s c t e. assert (P t <= P s - c).
        { apply (proj2 (lub t)). intros d w.
          pose proof (proj1 (lub s) _ (move s c t d e w)). lra. }
        lra.
    + split; [exact lub|].
      intros Q safe s. apply (proj2 (lub s)). intros d w.
      exact (walk_bound Q safe s d w).
  - intros [P [safe _]] s. exists (P s). intros d w.
    exact (walk_bound P safe s d w).
Qed.
End Walks.

(* m is the index of the last noise, so there are m+1 layers. The
   entropy of the fully washed state, not that of a decoded output,
   supplies the final capacity inequality. *)
Theorem after_noise_reserve (S N C D u : nat -> R) (m : nat) (a L M : R)
    (scale : 0 <= a <= 1)
    (gain : forall j, (j <= m)%nat -> N j - S j = C j - D j)
    (dial : forall j, (j <= m)%nat -> D j <= a * C j)
    (readout : forall j, (j <= m)%nat -> L <= D j)
    (control : forall j, (j < m)%nat -> N j <= S (Datatypes.S j) + (u (Datatypes.S j) - u j))
    (cap : N m + D m <= M) :
    ((1-a)*(INR m+1)+a)*L <= a*(M-S O + (u m-u O)).
Proof.
  assert (tick : forall j, (j <= m)%nat -> (1-a)*L <= a*(N j-S j)).
  { intros j hj. rewrite (gain j hj).
    pose proof (Rmult_le_compat_l (1-a) _ _ ltac:(lra) (readout j hj)).
    pose proof (dial j hj). lra. }
  assert (paid : forall j, (j <= m)%nat ->
            (1-a)*INR j*L <= a*(S j-S O + (u j-u O))).
  { induction j; intro hj.
    - simpl. lra.
    - rewrite S_INR. specialize (IHj ltac:(lia)).
      pose proof (tick j ltac:(lia)).
      pose proof (Rmult_le_compat_l a _ _ (proj1 scale) (control j hj)). lra. }
  specialize (paid m (Nat.le_refl m)).
  specialize (tick m (Nat.le_refl m)).
  specialize (readout m (Nat.le_refl m)).
  pose proof (Rmult_le_compat_l a (N m + L) M (proj1 scale) ltac:(lra)).
  lra.
Qed.

Print Assumptions walk_bound.
Print Assumptions least_allowance.
Print Assumptions after_noise_reserve.

Require Import UniversalCertificationCost.
(* A reserve for a concrete machine also bounds its entire remaining bill. *)
Theorem reserve_run (C : CertificationSystem) (P : cs_state C -> R)
    (H : forall s i, INR (cs_cost C i) + P (cs_step C s i) <= P s) s w :
  INR (cs_total_cost C w) + P (cs_run C w s) <= P s.
Proof.
  revert s. induction w as [|i w IH]; intro s.
  - simpl. lra.
  - cbn [cs_run cs_total_cost]. rewrite plus_INR.
    specialize (IH (cs_step C s i)). specialize (H s i). lra.
Qed.
