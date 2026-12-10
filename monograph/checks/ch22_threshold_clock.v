(* SCOPE NOTE: standalone proof scope. For Claim T25b the walk supplies the
   three- or four-copy recurrence and bounds on the extra ticks. Induction
   bounds that walk's clock; optimality over all tree walks is outside this lemma. *)
(* Compare the specified clean tree walk with its three/four-copy clock. *)
From Coq Require Import Arith Lia.
Module ThresholdClock.
Definition allowance h := 2*h*h + 6*h + 6.
Lemma allowance_step h : 3 * allowance h = 4*S h*S h + allowance (S h).
Proof. unfold allowance; ring. Qed.
Section Copies.
Variable changes : nat -> bool. (* argument h is the step from h to h+1 *)
Variable extra : nat -> nat.
Hypothesis ordinary : forall h, changes h = false -> extra h <= 4*S h*S h.
Hypothesis threshold : forall h, changes h = true -> extra h = 1.
Definition copies h := if changes h then 4 else 3.
Fixpoint base h := match h with 0 => 1 | S j => copies j * base j end.
Fixpoint ticks h := match h with 0 => 1 | S j => copies j * ticks j + extra j end.
Fixpoint jumps h := match h with 0 => 0 | S j =>
  if changes j then S (jumps j) else jumps j end.
Lemma jumps_le h : jumps h <= h.
Proof. induction h; simpl; [lia|destruct (changes h); lia]. Qed.
Theorem counted_copies h : base h = 3^(h-jumps h)*4^(jumps h).
Proof.
  induction h; [reflexivity|]. cbn [jumps base]. unfold copies at 1.
  destruct (changes h); rewrite IHh.
  - replace (S h - S (jumps h)) with (h-jumps h) by lia. rewrite Nat.pow_succ_r' by lia. ring.
  - pose proof (jumps_le h). replace (S h - jumps h) with (S (h-jumps h)) by lia.
    rewrite Nat.pow_succ_r' by lia. ring.
Qed.
Theorem threshold_clock_sandwich h : base h <= ticks h /\ ticks h + allowance h <= 7 * base h.
Proof.
  induction h as [|h [L U]]; [split; reflexivity|].
  cbn [base ticks]. unfold copies. pose proof (allowance_step h).
  destruct (changes h) eqn:E.
  - specialize (threshold h E). split; nia.
  - specialize (ordinary h E). split; nia.
Qed.
End Copies.
End ThresholdClock.
Print Assumptions ThresholdClock.counted_copies.
Print Assumptions ThresholdClock.threshold_clock_sandwich.
