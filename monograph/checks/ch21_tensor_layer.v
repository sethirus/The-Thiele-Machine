(* SCOPE NOTE: standalone proof scope. The entropy bound applies to any maps satisfying the four single-site laws below. The matrix instance supplies those maps. *)
From Coq Require Import Reals List Lra.
From Coq Require Logic.FunctionalExtensionality Logic.Classical_Prop.
Import ListNotations.
Open Scope R_scope.
Module TensorLayer.
Section Layer.
Context {state:Type}.
Variables erase noise:nat->state->state.
Variable entropy:state->R.
Variable ratio:R.
Definition defect i x := entropy (erase i x)-entropy x.
Fixpoint noisy ids x := match ids with
 | []=>x | i::rest=>noise i (noisy rest x) end.
Fixpoint erased ids x := match ids with
 | []=>x | i::rest=>erased rest (erase i x) end.
Definition coherence ids x := entropy (erased ids x)-entropy x.
(** Single-site identities and data processing on distinct sites are
    the mathematical inputs. No multi-site contraction is assumed. *)
Hypothesis fix_diagonal:forall i x,erase i (noise i x)=erase i x.
Hypothesis commute:forall i j x,i<>j -> erase i (noise j x)=noise j (erase i x).
Hypothesis local_bound:forall i x,defect i (noise i x)<=ratio*defect i x.
Hypothesis other_site_dpi:forall i j x,i<>j -> defect i (noise j x)<=defect i x.
Lemma commutes_through i ids : ~In i ids -> forall x,
 erase i (noisy ids x)=noisy ids (erase i x).
Proof. induction ids;cbn;intros;auto. rewrite commute,IHids;auto;tauto. Qed.
Lemma drops_through i ids : ~In i ids -> forall x,defect i (noisy ids x)<=defect i x.
Proof.
 induction ids;cbn;intros;[lra|].
 eapply Rle_trans;[apply other_site_dpi;intros ->;tauto|apply IHids;tauto].
Qed.
Lemma layer_diagonal ids : NoDup ids -> forall x,erased ids (noisy ids x)=erased ids x.
Proof.
 induction 1;cbn;intros;auto;rewrite fix_diagonal,commutes_through,IHNoDup;auto.
Qed.
(** Reading the erased state after a noisy layer gives the same entropy. *)
Lemma step_erased_entropy_invariant ids : NoDup ids -> forall x,
 entropy (erased ids (noisy ids x)) = entropy (erased ids x).
Proof. intros unique x; rewrite layer_diagonal by exact unique; reflexivity. Qed.
Theorem tensorizes ids : 0<=ratio -> NoDup ids -> forall x,
 coherence ids (noisy ids x)<=ratio*coherence ids x.
Proof.
 intros nonnegative unique;induction unique as [|i rest fresh unique IH];intro x.
 - unfold coherence;cbn;rewrite !Rminus_diag;rewrite Rmult_0_r;lra.
 - specialize (IH (erase i x)).
   pose proof(local_bound i (noisy rest x)) as first.
   pose proof(Rmult_le_compat_l ratio _ _ nonnegative (drops_through i rest fresh x)) as rest_dpi.
   assert (split_input:coherence (i::rest) x=defect i x+coherence rest (erase i x))
     by (unfold coherence,defect;cbn;ring).
   assert (split_output:coherence (i::rest) (noisy (i::rest) x)=
              defect i (noise i (noisy rest x))+coherence rest (noisy rest (erase i x))).
   { unfold coherence,defect;cbn;rewrite fix_diagonal,commutes_through by auto;ring. }
   rewrite split_output,split_input;nra.
Qed.
Theorem layer_gain ids : 0<=ratio -> NoDup ids -> forall x,
 (1-ratio)*coherence ids x<=entropy(noisy ids x)-entropy x.
Proof. intros R D x;pose proof(tensorizes _ R D x);unfold coherence in *;rewrite step_erased_entropy_invariant in H by auto;nra. Qed.
End Layer.
End TensorLayer.
Print Assumptions TensorLayer.layer_gain.

Module PhaseEntries.
Definition matrix := nat->nat->bool->R.
Definition samebit i a b:=Bool.eqb (Nat.testbit a i) (Nat.testbit b i).
Definition damp q i (M:matrix) :matrix := fun a b part=>
 (if samebit i a b then 1 else q)*M a b part.
Lemma complete_after q i M : damp 0 i (damp q i M)=damp 0 i M.
Proof.
 repeat (apply FunctionalExtensionality.functional_extensionality;intro);unfold damp;
 destruct (samebit i _ _);ring.
Qed.
Lemma disjoint_commute q i j M : damp 0 i (damp q j M)=damp q j (damp 0 i M).
Proof. repeat (apply FunctionalExtensionality.functional_extensionality;intro);unfold damp;ring. Qed.
Section DensityDomain.
Variable valid:matrix->Prop.
Variable q:R.
Hypothesis noise_valid:forall i A, valid A -> valid(damp q i A).
Hypothesis erase_valid:forall i A, valid A -> valid(damp 0 i A).
Definition density:={A:matrix|valid A}.
Definition noisy_site i (A:density):density:=
 exist _ _ (noise_valid i _ (proj2_sig A)).
Definition erase_site i (A:density):density:=
 exist _ _ (erase_valid i _ (proj2_sig A)).
Lemma same_density (x y:density):proj1_sig x=proj1_sig y -> x=y.
Proof. destruct x as [a A],y as [b B];cbn;intros ->;f_equal;apply Classical_Prop.proof_irrelevance. Qed.
Theorem matrix_layer (S:density->R)
 (local:forall i A,TensorLayer.defect erase_site S i (noisy_site i A)<=
 q^2*TensorLayer.defect erase_site S i A)
 (dpi:forall i j A,i<>j -> TensorLayer.defect erase_site S i (noisy_site j A)<=
 TensorLayer.defect erase_site S i A) ids : NoDup ids -> forall A,
 (1-q^2)*TensorLayer.coherence erase_site S ids A<=S(TensorLayer.noisy noisy_site ids A)-S A.
Proof.
 intros uniq A;apply TensorLayer.layer_gain;auto;try nra.
 - intros;apply same_density,complete_after.
 - intros;apply same_density,disjoint_commute.
Qed.
End DensityDomain.
End PhaseEntries.
Print Assumptions PhaseEntries.matrix_layer.
