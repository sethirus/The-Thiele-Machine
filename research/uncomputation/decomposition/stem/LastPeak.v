From Coq Require Import List Lia Bool Arith.
Require Import ch22_toll TreeHome TreePrices CleanFloor.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Definition side h b C := length (filter (inside b) C) <=? h+1.
Definition quiet h C := side h true C && side h false C.
Lemma quiet_side h b C : quiet h C=true -> side h b C=true.
Proof. unfold quiet;rewrite andb_true_iff;destruct b;tauto. Qed.
Lemma narrow_start h b C ms w D : 2<=h -> gplay (tpreds (S h)) (h+3) C ms w D ->
 In (root b) D -> throughout (side h b) C ms ->
 length (filter (inside b) C)<=1 -> In (root b) C.
Proof.
 intros T P I all small.
 pose proof (restrict_room _ _ (local_feeder h b) _ _ _ _ _ _ P (always_fits _ _ _ _ all)) as local.
 destruct (reindex _ _ _ _ _ _ _ local (trace_inside _ _) _ (NoDup_nodup _ _) (initial_image b C))
    as (ns&z&Q&sub&L&R&img).
 change (gplay (tpreds h) (h+1) (subboard b C) ns z Q) in sub.
 destruct (in_dec Nat.eq_dec (root b) C) as [ok|no];auto;exfalso.
 assert (notRoot:~In 1 (subboard b C)).
 { intro X. apply (initial_image b C) in X as (v&V&W). apply filter_In in V as [J K].
   apply no. replace (root b) with v;auto.
   assert (U:v<4) by (apply (proj2 (rename_bound b v ltac:(lia) 1));rewrite W;cbn;lia).
   destruct v as [|[|[|[|v]]]];try lia;destruct b;vm_compute in W |- *;congruence. }
 pose proof (projected_size b C).
 pose proof (image_root b D Q img I) as found.
 destruct h as [|k];[lia|].
 destruct (prefix_to_root _ _ _ _ _ _ sub notRoot found) as (a&r&u&B&E&G&cost&slot&roots).
 destruct (last_branch_play _ _ _ _ _ _ G (small_start (subboard b C) ltac:(lia)) roots)
   as (d&pre&s&A&tail&t&xs&y&F&_&_&_&_&_&_&reach&_&hit).
 pose proof (a_tree_takes_two_more_than_its_height k _ _ _ _ ltac:(lia) reach hit);lia.
Qed.

Lemma earlier_prefix good C a b : throughout good C (a++b) -> throughout good C a.
Proof.
 revert C. induction a as [|m a IH];intros C A.
 - split;[exact (throughout_start _ _ _ A)|exact I].
 - destruct A as [start tail];split;[exact start|apply IH;exact tail].
Qed.
Lemma tall_side b C : In (root b) C -> 1<=length (filter (inside b) C).
Proof.
 intros V. assert (I:In (root b) (filter (inside b) C)) by (apply filter_In;split;[auto|apply is_root]).
 destruct (filter _ C);[contradiction|simpl;lia].
Qed.
Lemma single_after h b C m B w ms z D :
 2<=h -> length (filter (inside b) C)<=1 ->
 gmstep (tpreds (S h)) (h+3) C m B w ->
 gplay (tpreds (S h)) (h+3) B ms z D ->
 throughout (quiet h) B ms -> In (root b) D -> In (root b) C.
Proof.
 intros T size H P low hit.
 eapply (narrow_start h b C (m::ms) (w+z) D);[lia|econstructor;eauto|auto| |lia].
 split;[apply Nat.leb_le;lia|].
 rewrite (step_board _ _ _ _ _ _ H).
 eapply throughout_weaken;[apply quiet_side|exact low].
Qed.

Lemma no_clean_peak h b cost C a u B :
 6<=h -> floor_at h cost -> occ b C=false ->
 gplay (tpreds (S h)) (h+3) C a u B ->
 throughout (occ (negb b)) C a ->
 branch_marks (inside b) a<=cost+1 ->
 length (filter (inside b) B)<=1 -> ~In (root b) B.
Proof.
 intros T F off P throughoutA cheap small hit.
 destruct (extract _ _ _ _ _ _ b 1 P (reserve_if _ _ _ _ _ throughoutA (opposite_reserves b)))
   as (xs&z&Q&path&amount&img).
 rewrite (filtered_empty _ _ off) in path;cbn [nodup map] in path.
 replace (h+3-1) with (h+2) in path by lia.
 assert (tiny:sameb Q [1]).
 { intros x;rewrite (image_singleton b B Q img x);apply single_root.
   - change (length (subboard b B)<=1). pose proof (projected_size b B);lia.
   - exact (image_root b B _ (initial_image b B) hit). }
 pose proof (two_to_clean h cost T F xs z Q path tiny);lia.
Qed.

(** Start the clock when the last empty child is ready to begin.
    At the last peak on either side the *other* child has a lone root.
    A cheap play cannot have completed the newly started child alone. *)
Theorem last_peak h b cost C ms w D :
 6<=h -> floor_at h cost -> occ b C=false ->
 length C<=h+3 -> gplay (tpreds (S h)) (h+3) C ms w D ->
 throughout (occ (negb b)) C ms ->
 branch_marks (inside b) ms<=cost+1 ->
 length D<h+3 -> (forall x, In (root x) D) ->
 exists a tail B u z, ms=a++tail /\ w=u+z /\
   gplay (tpreds (S h)) (h+3) C a u B /\
   gplay (tpreds (S h)) (h+3) B tail z D /\
   length (filter (inside b) B)=h+2 /\
   length (filter (inside (negb b)) B)=1 /\ In (root (negb b)) B.
Proof.
 intros T F off L G cover cheap room roots.
 assert (endQ:quiet h D=true).
 { apply andb_true_iff. pose proof (two_counts true D) as both.
   change (length (filter (inside true) D)+length (filter (inside false) D)<=length D) in both.
   pose proof (tall_side true D (roots true)). pose proof (tall_side false D (roots false)).
   split;apply Nat.leb_le;lia. }
 destruct (last_bad_board _ _ _ _ _ _ G _ endQ) as [low|cut].
 { pose proof (throughout_weaken _ _ _ _ (quiet_side h b) low) as small.
   pose proof (narrow_start h b C ms w D ltac:(lia) G (roots b) small
     ltac:(rewrite (filtered_empty _ _ off);simpl;lia)) as hit.
   pose proof (occ_root _ _ hit);congruence. }
 destruct cut as (a&B&u&m&E&k&tail&z&eq&sum&P&bad&H&R&low).
 subst ms. rewrite add_marks in cheap.
 pose proof (segment_end_space _ _ _ _ _ _ P L) as size.
 pose proof (two_counts b B) as parts.
 assert (no:length (filter (inside b) B)>1).
 { destruct (le_dec (length (filter (inside b) B)) 1) as [tiny|large];[|lia].
   exfalso. apply (no_clean_peak h b cost C a u B T F off P
     (earlier_prefix _ _ _ _ cover) ltac:(lia) tiny).
   exact (single_after h b B m E k tail z D ltac:(lia) tiny H R low (roots b)). }
 assert (high:h+2<=length (filter (inside b) B)).
 { assert (A:side h (negb b) B=true) by (apply Nat.leb_le;lia).
   assert (N:side h b B=false) by (unfold quiet in bad;destruct b;cbn [negb] in A;rewrite A in bad;[rewrite andb_true_r in bad|];auto).
   unfold side in N;apply Nat.leb_gt in N;lia. }
 assert (J:In (root (negb b)) B).
 { eapply (single_after h (negb b) B m E k tail z D);auto;lia. }
 pose proof (tall_side _ _ J).
 exists a,(m::tail),B,u,(k+z);repeat split;auto;try lia.
 econstructor;eauto.
Qed.
Print Assumptions last_peak.
