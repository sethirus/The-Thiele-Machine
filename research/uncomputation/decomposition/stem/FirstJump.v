(** Close the first jump on the original height-36 tree. *)
From Coq Require Import Lia List Arith Bool.
Require Import ch22_toll Track TreeHome TreePrices Bridge Layout Projection StemProof.
Import ListNotations.

Theorem no_attempt : ~ attempt 5 31 1.
Proof.
 intros (ms&w&D&G&B&R&T).
 assert (empty:tidy 5 []) by (split;[constructor|intros x []]).
 destruct (tree_first [] ms w D G empty ltac:(cbn;lia) [] (NoDup_nil _) (sameb_refl []))
  as (X&P&I).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ G empty) as good.
 pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ G (Nat.le_0_l _)) as size.
 destruct (stem_last D _ T (repeat_length _ _) good
   ltac:(rewrite empty_load;lia) X (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))
   ltac:(rewrite strip_empty,app_nil_r;exact I)) as (ns&Y&Q&hit).
 pose proof (FastConstruction.gjoin _ _ _ _ _ _ _ _ _ P Q) as final.
 exact (no_long_stem _ _ _ final ltac:(lia) hit).
Qed.

Theorem first_jump : floor_at 36 32.
Proof. exact (first_jump_if_no_stem no_attempt). Qed.

Theorem through_66 h : 1<=h<=66 -> exact_at h.
Proof.
 intros H;split;[apply all_upper;lia|].
 unfold price. destruct (h<=?4) eqn:F;[intros ms w D G R;lia|].
 apply Nat.leb_gt in F. destruct (h<=?35) eqn:L.
 - intros ms w D G R. apply (outgoing h ms w D);auto;lia.
 - apply Nat.leb_gt in L. rewrite (proj2 (Nat.leb_le h 66) ltac:(lia)).
   replace (h-4) with (32+(h-36)) by lia.
   exact (propagate 36 32 h ltac:(lia) ltac:(lia) first_jump).
Qed.

Theorem last_jump_only :
 (forall h, 1<=h<=133 -> exact_at h) <->
 ~SparePrice.affordable 66 62 true.
Proof.
 rewrite price_reduction.
 pose proof (proj1 (no_spare 35 30 ltac:(lia)) first_jump);tauto.
Qed.
Print Assumptions first_jump.
Print Assumptions through_66.
Print Assumptions last_jump_only.

Theorem return_through_43 h : 5<=h<=43 ->
  paid_trip h (price h) 1 /\
  forall w z,paid_trip h w z -> price h<=w /\ 1<=z.
Proof.
 intro H.
 assert (bounds:forall w z, paid_trip h w z -> price h<=w /\ 1<=z).
 { intros w z P. split;[|exact (proj2 (both_floors h w z ltac:(lia) P))].
   destruct P as (D&ms&down&R&G&_).
   exact (proj2 (through_66 h ltac:(lia)) ms w D G R). }
 split;[|auto].
 destruct (return_bounds h ltac:(lia)) as (w&z&T&Z&low&middle&_).
 specialize (bounds w z T).
 assert (price h=w).
 { unfold price in *. destruct (h<=?4) eqn:L;[apply Nat.leb_le in L;lia|].
   destruct (h<=?35) eqn:M;[apply Nat.leb_le in M;lia|apply Nat.leb_gt in M].
   destruct (h<=?66) eqn:K;[lia|apply Nat.leb_gt in K;lia]. }
 rewrite H0;replace 1 with z by lia;exact T.
Qed.
Print Assumptions return_through_43.
