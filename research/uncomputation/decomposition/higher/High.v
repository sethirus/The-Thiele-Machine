From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll Cut Track TreeHome TreePrices Mixed Release Stranded BackCut PriceCut TripCut ReturnEnd Jump TwoHome ReturnGap TallTrip TallCut.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards LastPennyGuard.
Lemma high_price h : 67<=h -> price h=h-3.
Proof.
 intro T;unfold price.
 rewrite (proj2 (Nat.leb_gt h 4) ltac:(lia)),(proj2 (Nat.leb_gt h 35) ltac:(lia)),
 (proj2 (Nat.leb_gt h 66) ltac:(lia));auto.
Qed.

Theorem high_start h w : 69<=S h<=133 -> paid_trip (S h) w 1 ->
 w<=S h-3 -> tall_round h 1.
Proof.
 intros H (C&ms&down&R&P&homeplay) limit.
 destruct (prefix_to_root _ _ _ _ _ _ P ltac:(simpl;tauto) R)
   as (pre&rest&z&Q&E&_);subst ms.
 destruct (gplay_split _ _ _ _ _ _ _ P) as (a&rem&B&A&G&sum).
 inversion G as [|? ? ? k ? t ? step tail];subst.
 inversion step as [X j J fresh ready space| |];subst.
 pose proof (has_roots _ _ ready) as roots.
 destruct (tall_cut h pre a B ltac:(lia) ltac:(lia) A space roots)
   as (b&ns&marks&Y&sub&found&slot&img&bound&less&pin).
 specialize (less ltac:(lia)).
 pose proof (proj2 (prices_through_133 h ltac:(lia)) ns marks Y sub found) as low.
 rewrite high_price in low by lia.
 assert (I:linked b (1::B) Y).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 assert (hidden:pinned h (negb b) (1::B)).
 { destruct (pin ltac:(lia)) as (xs&hiddenQ&play&linkQ).
   exists xs,hiddenQ;split;[auto|].
   unfold linked;cbn [filter];rewrite root_off;exact linkQ. }
 pose proof (gplay_join _ _ _ _ _ _ _ _ _ tail homeplay) as full.
 replace (S h+2) with (h+3) in full by lia.
 pose proof (must_spend h (negb b) _ _ _ ltac:(lia) hidden full).
 pose proof (disjoint_spending (inside (negb b)) (visible b)
   ltac:(intros x V;unfold visible;rewrite V;auto) (rest++down)) as total.
 rewrite (count_all _ _ _ _ _ _ full) in total.
 pose proof (gplay_nodup _ _ _ _ _ _ sub (NoDup_nil _)) as nd.
 pose proof (after_merge h b _ _ _ _ full eq_refl ltac:(lia) ltac:(cbn [length];lia) Y nd I) as home.

 exists ns,marks,Y,0,Y,[true]. split;auto. split;auto. split.
 - change (moves h Y [false] 0 Y [true]).
   apply (along h Y [false] [true] 0 Y [true]);[assert (K:held Y=true) by (apply memb_spec;auto);rewrite K;constructor|cbn [load];lia|constructor].
 - split;[lia|split;[reflexivity|exact home]].
Qed.

Lemma shrink h : 5<=h -> forall n,69<=h+n<=133 -> tall_round h n -> tall_round 5 (h+n-5).
Proof.
 intro T. induction T as [|h T IH];intros n X R.
 - replace (5+n-5) with n by lia;auto.
 - replace (S h+n-5) with (h+S n-5) by lia.
   apply IH;[lia|]. apply tall_trip;auto;lia.
Qed.
Theorem height_five h : 69<=h<=133 -> paid_trip h (price h) 1 -> tall_round 5 (h-5).
Proof.
 intros T P. destruct h;[lia|]. replace (S h-5) with (h+1-5) by lia.
 apply shrink;[lia|lia|]. eapply (high_start h (price (S h)));[lia|exact P|rewrite high_price by lia;lia].
Qed.
Print Assumptions height_five.
