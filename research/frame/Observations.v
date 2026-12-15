(* Scope checks for 117e-f using the definitions in the two editions. *)
From Coq Require Import Arith List Lia.
Require Import ch23_what_a_run_computes.
Import DeclaredInterface.

Section Visible.
Variables X H I O : Type.
Variable step : X -> I -> X.
Variable update : X -> H -> I -> H.
Variable read : X -> O.

Definition plain s (allowed : list I -> Prop) o :=
  exists tr, allowed tr /\ read (run I step s tr) = o.
Definition hidden (s : X*H) (allowed : list I -> Prop) o :=
  exists tr, allowed tr /\ read (fst (run I (paired X H I step update) s tr)) = o.

(* The allowed trials can differ between start and finish. Each is
   unchanged by adding the memory. *)
Theorem same_gains s t before after C :
  newly O (hidden s before) (hidden t after) C <->
  newly O (plain (fst s) before) (plain (fst t) after) C.
Proof.
  apply newly_invariant; intro o; apply unused_memory.
Qed.

(* Equality of streams is pointwise. No choice of a last tick is required. *)
Fixpoint prefix (commands : nat -> I) n :=
  match n with
  | Datatypes.O => nil
  | S j => prefix commands j ++ (commands j :: nil)
  end.

Theorem stream_agreement s commands n :
  read (fst (run I (paired X H I step update) s (prefix commands n))) =
  read (run I step (fst s) (prefix commands n)).
Proof.
  exact (same_reads_on_every_continuation X (X*H) I O step
    (paired X H I step update) read (fun u => read (fst u)) fst
    (fun _ _ => eq_refl) (fun _ => eq_refl) s (prefix commands n)).
Qed.
End Visible.

Theorem parity_alone_is_insufficient :
  (guarantee nat (eq 2) (fun x => Nat.even x = true) <->
   guarantee nat (eq 4) (fun x => Nat.even x = true)) /\
  ~(forall C, guarantee nat (eq 2) C <-> guarantee nat (eq 4) C).
Proof.
  split.
  - unfold guarantee. split; intros _ x H; subst x; reflexivity.
  - intro H. pose proof (proj1 (same_guarantees_iff_same_outcomes nat _ _) H 2).
    intuition discriminate.
Qed.

Theorem saved_flip b :
  fst (sample (sample (b,None))) = b /\
  snd (b, @None bool) <> Some (negb b) /\
  forall n, snd (Nat.iter (S n) sample (b,None)) = Some (negb b).
Proof.
  destruct (timed_gate b) as [_ [back kept]]. repeat split; auto; discriminate.
Qed.

Theorem zero_prefix_is_open n :
  exists x y, (forall k, k < n -> x k = y k /\ x k = false) /\
     eventually x false /\ eventually y true /\ ~ eventually y false.
Proof.
  (* Both turn on at n. Only one stays on. *)
  exists (Nat.eqb n), (Nat.leb n).
  split.
  - intros k K. rewrite (proj2 (Nat.eqb_neq n k) ltac:(lia)). split; [symmetry; apply Nat.leb_gt; assumption | reflexivity].
  - split; [exists (S n); intros k K; apply Nat.eqb_neq; lia|]. split.
    + exists n. intros k K. apply Nat.leb_le; assumption.
    + intros [j J]. specialize (J (n+j) ltac:(lia)). apply Nat.leb_gt in J. lia.
Qed.

Print Assumptions same_gains.
Print Assumptions stream_agreement.
Print Assumptions parity_alone_is_insufficient.
Print Assumptions saved_flip.
Print Assumptions zero_prefix_is_open.
Print Assumptions permitted_observations_agree.

Require Import UniversalCertificationCost.
(* A single allowed continuation that produces different readings
   rules out a common answer for the two starting states. *)
Theorem separating_trial (C : CertificationSystem) s t w :
  cs_cert C (cs_run C w s) <> cs_cert C (cs_run C w t) ->
  ~ (forall o, plain _ _ _ (cs_step C) (cs_cert C) s (fun u => u=w) o <->
               plain _ _ _ (cs_step C) (cs_cert C) t (fun u => u=w) o).
Proof.
  assert (E : forall l x, run _ (cs_step C) x l = cs_run C l x).
  { induction l; intros; simpl; auto. }
  intros D H. apply D.
  destruct (proj1 (H (cs_cert C (cs_run C w s))) (ex_intro _ w (conj eq_refl
    (f_equal (cs_cert C) (E w s))))) as [u [-> A]].
  rewrite E in A. symmetry. exact A.
Qed.
