From Coq Require Import Arith Lia Bool List.
Require Import ch22_toll Cut Track Mixed FirstJump Second Jump Retained TreePrices.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch TwoGuards.
Lemma shorter_pay u v :
 wipe (u++[false]) v -> exists t,v=t++[false] /\ wipe u t.
Proof.
 revert v;induction u as [|x u IH];intros v T;cbn [app] in T;inversion T;subst.
 - match goal with K:wipe [] _ |- _ => inversion K end.
 - exists (false::u);split;[reflexivity|constructor].
 - match goal with K:wipe (u++[false]) _ |- _ => destruct (IH _ K) as (t&->&step) end.
   exists (x::t);split;[reflexivity|constructor;auto].
Qed.

Lemma stop_earlier h C u w D v :
 moves h C u w D v -> top (held D) v=true -> forall xs,u=xs++[false] ->
 exists F ys k,moves h C xs k F ys /\ k<=w /\ top (held F) ys=true.
Proof.
 intro P;induction P as [C v|C u m B a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH];
   intros goal xs E;rewrite E in *.
 - exfalso. revert goal;generalize (held C);clear;induction xs as [|x xs IH];intros p;cbn;[discriminate|apply IH].
 - destruct (IH goal xs eq_refl) as (F&ys&k&Path&A&B2).
   rewrite load_tail in size. exists F,ys,(a+k);split;[eapply tree;eauto|split;[lia|auto]].
 - destruct (shorter_step _ _ _ tick) as [hit|(z&->&step)].
   + exists C,xs,0;split;[constructor|split;[lia|exact hit]].
   + destruct (IH goal z eq_refl) as (F&ys&k&Path&A&B2). rewrite load_tail in size.
     exists F,ys,k;split;[eapply along;eauto|auto].
 - destruct (shorter_pay _ _ tick) as (z&->&step).
   destruct (IH goal z eq_refl) as (F&ys&k&Path&A&B2). rewrite load_tail in size.
   exists F,ys,(S k);split;[eapply pay;eauto|split;[lia|auto]].
Qed.
Lemma shrink_to h n k w : k<=n -> play_to h n w -> play_to h k w.
Proof.
 intro L;induction L;[auto|].
 intros (a&z&C&r&D&v&P&R&M&budget&goal).
 apply IHL.
 destruct (stop_earlier _ _ _ _ _ _ M goal (repeat false m)
   ltac:(replace (S m) with (m+1) by lia;rewrite repeat_app;auto)) as (F&ys&cost&Q&A&hit).
 exists a,z,C,cost,F,ys;split;auto;split;auto;split;auto;split;auto;lia.
Qed.

Theorem tall_price h n : 6<=h<=133 -> 67<=h+n -> ~play_to h n (h-4).
Proof.
 intros H S0 P.
 destruct (le_dec h 35).
 - pose proof (shrink_to h n (67-h) _ ltac:(lia) P) as at67.
   apply no_two_mark_foot.
   replace (h-4) with (1+(h-5)) in at67 by lia.
   exact (all_cuts h (67-h) ltac:(lia) ltac:(lia) at67).
 - destruct P as (a&w&C&r&D&v&G&R&M&budget&goal).
   pose proof (proj2 (prices_through_133 h ltac:(lia)) a w C G R) as floor.
   unfold price in floor;rewrite (proj2 (Nat.leb_gt h 4) ltac:(lia)),(proj2 (Nat.leb_gt h 35) ltac:(lia)) in floor.
   destruct (h<=?66);[|lia].
   assert (A:attempt h n (h-4)).
   { exists a,w,C;split;auto;split;[lia|split;auto].
     eapply free_finish;[exact M|lia|auto]. }
   pose proof (reduce_second h n ltac:(lia) A) as Q.
   apply no_two_mark_foot. apply (all_cuts 35 32 ltac:(lia) eq_refl).
   exact (shrink_to 35 (n+(h-35)) 32 _ ltac:(lia) (from_attempt _ _ _ Q)).
Qed.
Print Assumptions tall_price.
