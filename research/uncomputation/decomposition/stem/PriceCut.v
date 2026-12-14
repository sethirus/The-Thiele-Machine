From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll TreeHome TreePrices Cut LastPeak Track BackCut.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Lemma left_price h b prefix w B :
 6<=h -> gplay (tpreds (S h)) (h+3) [] prefix w B ->
 length (filter (inside b) B)=1 -> In (root b) B ->
 1<=branch_marks (inside b) prefix.
Proof.
 intros T G small hit.
 destruct (extract _ _ _ _ _ _ b 0 G (reserve_zero _ _ _))
   as (xs&z&Q&P&amount&img).
 rewrite Nat.sub_0_r in P;cbn [map nodup filter] in P.
 destruct z;[exfalso|lia].
 apply (no_free_clean_above_six _ T _ _ P).
 intro x;rewrite (image_singleton b B Q img x).
 apply single_root.
 - change (length (subboard b B)<=1);pose proof (projected_size b B);lia.
 - exact (image_root b B _ (initial_image b B) hit).
Qed.
Lemma history h b B tail u D :
 gplay (tpreds (S h)) (h+3) B tail u D ->
 length (filter (inside b) B)=1 -> In (root b) B ->
 branch_marks (inside b) tail=0 -> pinned h b D.
Proof.
 intros G small hit free.
 assert (img:linked b B [1]).
 { intros x;rewrite <- (initial_image b B x).
   symmetry. apply single_root.
   - change (length (subboard b B)<=1);pose proof (projected_size b B);lia.
   - exact (image_root b B _ (initial_image b B) hit). }
 pose proof (restrict_play _ _ (local_feeder h b) _ _ _ _ _ G) as sub.
 destruct (reindex _ _ _ _ _ _ _ sub (trace_inside _ _) [1]
    ltac:(constructor;[simpl;tauto|constructor]) img) as (ns&z&Q&P&L&Z&E).
 assert (z=0) by lia;subst z;exists ns,Q;auto.
Qed.
Theorem paid_cut h pre t B :
 5<=h -> t<=h-3 ->
 gplay (tpreds (S h)) (S h+2) [] pre t B ->
 length B<S h+2 -> (forall b,In (root b) B) ->
 exists b ns marks Q, gplay (tpreds h) (h+2) [] ns marks Q /\
   In 1 Q /\ length Q<h+2 /\ linked b B Q /\
   marks<=t /\ (6<=h -> marks<t) /\
   (6<=h -> marks+1=t -> pinned h (negb b) B).
Proof.
 intros T max P slot hit.
 destruct (child_origin _ _ _ _ T P slot hit) as
  (b&ns&marks&Q&G&R&size&I&cheap&less&a&C&u&path&z&E&A&empty&H&live&count&strict).
 exists b,ns,marks,Q. split;auto. split;auto. split;auto. split;auto. split;auto. split;auto.
 intros tall same. specialize (strict tall).
 assert (n:length C<=h+3)
   by (pose proof (segment_end_space _ _ _ _ _ _ A (Nat.le_0_l _));lia).
 replace (S h+2) with (h+3) in A,H by lia.
 destruct (last_peak h b (h-5) C path z B tall (all_height_last_penny_floor _ tall)
   empty n H live ltac:(lia) ltac:(lia) hit)
   as (climb&after&Y&d&e&pathEq&sum&up&down&peak&tiny&held).
 pose proof (gplay_join _ _ _ _ _ _ _ _ _ A up) as before.
 pose proof (left_price h (negb b) _ _ _ tall before tiny held) as leftCharge.
 apply (history _ _ _ _ _ _ down tiny held).
 pose proof (disjoint_spending _ _ (apart b) pre) as total.
 rewrite (count_all _ _ _ _ _ _ P) in total.
 rewrite E,pathEq,!add_marks in total.
 rewrite pathEq,add_marks in count. rewrite add_marks in leftCharge;lia.
Qed.
