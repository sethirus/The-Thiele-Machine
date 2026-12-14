From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll TreeHome TreePrices Cut Track Mixed Anchor Signals Stranded Release BackCut ForwardCut Thrift NoWaste.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.
Lemma tall_outward h b C u k D v :
 5<=h -> moves (S h) C u k D v -> 69<=S h+length u -> efficient (S h) C u k -> k<=2 -> top (held D) v=true ->
 back (S h) D v -> (1<k -> guarded h C) ->
 forall Q,NoDup Q -> linked b C Q ->
 exists F z,NoDup F /\ linked b D F /\ moves h Q (nest C u) z F (nest D v) /\
   z<=k /\ (z=k -> pinned h (negb b) C -> pinned h (negb b) D).
Proof.
 intros T P.
 induction P as [C u|C u m B a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH];
   intros high efficientC budget goal R K Q N I.
 - exists Q,0;split;auto;split;auto;split;[constructor|auto].
 - assert (cheap:efficient (S h) B u r).
   { intros X l p G hit;pose proof (efficientC _ _ _ (tree _ _ _ _ _ _ _ _ _ H size G) hit);lia. }
   assert (next:1<r -> guarded h B).
   { intro L. assert (a=0) by lia;subst a;exact (guards_step _ _ _ _ (K ltac:(lia)) H). }
   assert (live:both C=true).
   { eapply keep_both;[exact T|eapply tree;[exact H|exact size|exact tail]|auto|auto|auto|auto|auto]. }
   pose proof (keep_both h B u r D v T tail high goal R cheap next) as afterB.
   destruct (inside (negb b) (sq m)) eqn:on.
   + destruct (side_only _ _ _ _ _ _ Q u H on I) as [J E].
     destruct (IH high cheap ltac:(lia) goal R next Q N J) as (F&z&W&A&P&Z&V).
     exists F,z;split;auto;split;auto;split;[rewrite E;auto|]. split;[lia|].
     intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;lia].
   + destruct (stays h C m B a b Q u H (both_side _ _ live) (both_side _ _ afterB) size N I)
       as (M&j&U&J&cost&step).
     destruct (IH high cheap ltac:(lia) goal R next M U J) as (F&z&W&A&P&Z&V).
     exists F,(j+z);split;auto;split;auto;split;[eapply join_moves;eassumption|].
     split;[lia|]. intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;congruence].
 - assert (L:length u=length t) by (clear - tick;induction tick;cbn;auto).
   assert (cheap:efficient (S h) C t r).
   { intros X l p G hit;exact (efficientC _ _ _ (along _ _ _ _ _ _ _ tick size G) hit). }
   destruct (IH ltac:(lia) cheap budget goal R K Q N I) as (F&z&W&A&P&Z&V).
   pose proof (keep_both h C t r D v T tail ltac:(lia) goal R cheap K) as H.
   exists F,z;split;auto;split;auto;split;[|tauto].
   eapply (along h Q (nest C u) (nest C t));[apply far;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
 - assert (L:length u=length t) by (clear - tick;induction tick;cbn;auto).
   assert (cheap:efficient (S h) C t r).
   { intros X l p G hit;pose proof (efficientC _ _ _ (pay _ _ _ _ _ _ _ tick size G) hit);lia. }
   assert (next:1<r -> guarded h C) by (intros;exfalso;lia).
   destruct (IH ltac:(lia) cheap ltac:(lia) goal R next Q N I) as (F&z&W&A&P&Z&V).
   pose proof (keep_both h C t r D v T tail ltac:(lia) goal R cheap next) as H.
   exists F,(S z);split;auto;split;auto;split;[|split;[lia|intro E;apply V;lia]].
   eapply (pay h Q (nest C u) (nest C t));[apply later;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
Qed.
