From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll TreeHome TreePrices Cut Track Mixed Anchor Signals Stranded Release BackCut ForwardCut.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.
Lemma blocked h C moves D w : 7<=h -> w<=1 -> both C=false ->
 gplay (tpreds (S h)) (h+3) C moves w D -> ~ (forall b,In (root b) D).
Proof.
 intros tall cheap off G roots.
 destruct(last_branch_play _ _ _ _ _ _ G off roots) as
 (b&a&s&B&tail&t&ns&z&Q&part&total&P&T&empty&kept&sub&charge&hit).
 replace(h+3-1) with (h+2) in sub by lia.
 pose proof(single_budget b tail);rewrite (count_all _ _ _ _ _ _ T) in H.
 pose proof(all_height_last_penny_floor h ltac:(lia) _ _ _ sub hit);lia.
Qed.
Lemma locked h A w : 7<=h -> w<=1 -> both A=false -> forall C u,back (S h) C u ->
 forall ms,gplay (tpreds (S h)) (h+3) (branches A) ms w (branches C) -> ~lit C u.
Proof.
 intros T cheap E C u R. induction R as [F u Z small|C u m D G size R IH|C u v G size R IH];intros ms P litC.
 - destruct small as [small|empty];[lia|subst F]. destruct litC as [L|L];[discriminate|lia].
 - destruct (free_below h C u m D litC G size) as (xs&F).
   specialize (IH (ms++xs)). rewrite <- (Nat.add_0_r w) in IH. apply (IH (gplay_join _ _ _ _ _ _ _ _ _ P F)).
   exact (keep_lit _ _ _ _ _ litC G
      (blocked _ _ _ _ _ T cheap (below_off _ E) P)).
 - apply (IH ms P (keep_upper _ _ _ litC G)).
Qed.
Lemma toll_below h C u k D v : moves (S h) C u k D v ->
 exists ms w,gplay (tpreds (S h)) (h+3) (branches C) ms w (branches D) /\ w<=k.
Proof.
 intro P. induction P as [C u|C u m B a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH].
 - exists [],0;split;[constructor|lia].
 - destruct IH as (ms&w&G&W).
   assert (P:gplay (tpreds (S h)) (h+3) C [m] (a+0) B).
   { replace (h+3) with (S h+2) by lia;econstructor;eauto;constructor. }
   pose proof (restrict_play _ _ (local_input (S h)) _ _ _ _ _ P) as sub.
   assert (amt:branch_marks below_parent [m]<=a) by (inversion H;subst;cbn [branch_marks];try lia;destruct (below_parent v0);lia).
   eexists;eexists;split;[eapply gplay_join;[exact sub|exact G]|lia].
 - auto.
 - destruct IH as (ms&w&G&W);exists ms,w;auto.
Qed.

Lemma tall_protected h C u k D v :
 7<=h -> moves (S h) C u k D v -> top (held D) v=true -> back (S h) D v ->
 (1<k -> guarded h C) -> both C=true.
Proof.
 intros T P goal R K. destruct (le_dec k 1) as [few|];[|apply now_both with h;apply K;lia].
 destruct (both C) eqn:E;auto;exfalso.
 destruct (toll_below _ _ _ _ _ _ P) as (ms&w&Q&W).
 apply (locked h C w T ltac:(lia) E D v R ms Q).
 destruct (held D) eqn:L;[left;auto|right].
 destruct (Nat.eq_dec (load v) 0) as [Z|];[|lia].
 rewrite (proj1 (unlit _ Z)) in goal;discriminate.
Qed.
Lemma tall_outward h b C u k D v :
 7<=h -> moves (S h) C u k D v -> k<=2 -> top (held D) v=true ->
 back (S h) D v -> (1<k -> guarded h C) ->
 forall Q,NoDup Q -> linked b C Q ->
 exists F z,NoDup F /\ linked b D F /\ moves h Q (nest C u) z F (nest D v) /\
   z<=k /\ (z=k -> pinned h (negb b) C -> pinned h (negb b) D).
Proof.
 intros T P.
 induction P as [C u|C u m B a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH];
   intros budget goal R K Q N I.
 - exists Q,0;split;auto;split;auto;split;[constructor|auto].
 - assert (next:1<r -> guarded h B).
   { intro L. assert (a=0) by lia;subst a;exact (guards_step _ _ _ _ (K ltac:(lia)) H). }
   assert (live:both C=true).
   { eapply tall_protected;[exact T|eapply tree;[exact H|exact size|exact tail]|auto|auto|auto]. }
   pose proof (tall_protected h B u r D v T tail goal R next) as afterB.
   destruct (inside (negb b) (sq m)) eqn:on.
   + destruct (side_only _ _ _ _ _ _ Q u H on I) as [J E].
     destruct (IH ltac:(lia) goal R next Q N J) as (F&z&W&A&P&Z&V).
     exists F,z;split;auto;split;auto;split;[rewrite E;auto|]. split;[lia|].
     intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;lia].
   + destruct (stays h C m B a b Q u H (both_side _ _ live) (both_side _ _ afterB) size N I)
       as (M&j&U&J&cost&step).
     destruct (IH ltac:(lia) goal R next M U J) as (F&z&W&A&P&Z&V).
     exists F,(j+z);split;auto;split;auto;split;[eapply join_moves;eassumption|].
     split;[lia|]. intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;congruence].
 - destruct (IH budget goal R K Q N I) as (F&z&W&A&P&Z&V).
   pose proof (tall_protected h C t r D v T tail goal R K).
   exists F,z;split;auto;split;auto;split;[|tauto].
   eapply (along h Q (nest C u) (nest C t));[apply far;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
 - assert (next:1<r -> guarded h C) by (intros;exfalso;lia).
   destruct (IH ltac:(lia) goal R next Q N I) as (F&z&W&A&P&Z&V).
   pose proof (tall_protected h C t r D v T tail goal R next).
   exists F,(S z);split;auto;split;auto;split;[|split;[lia|intro E;apply V;lia]].
   eapply (pay h Q (nest C u) (nest C t));[apply later;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
Qed.
