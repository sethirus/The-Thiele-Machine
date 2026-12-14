From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll Cut Track TreeHome TreePrices Mixed Release Stranded BackCut PriceCut TripCut ReturnEnd Jump TwoHome.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards LastPennyGuard.

Lemma must_spend h b C ms z :
 6<=h -> pinned h b C -> gplay (tpreds (S h)) (h+3) C ms z [] ->
 1<=branch_marks (inside b) ms.
Proof.
 intros T (a&Q&H&I) G.
 pose proof (restrict_play _ _ (local_feeder h b) _ _ _ _ _ G) as sub.
 assert (N:NoDup Q) by (eapply gplay_nodup;[exact H|constructor;[simpl;tauto|constructor]]).
 destruct (reindex _ _ _ _ _ _ _ sub (trace_inside _ _) Q N I) as (ns&w&D&P&L&W&E).
 assert (D=[]).
 { destruct D as [|v D];auto;exfalso;assert (A:In v (v::D)) by (left;auto).
   apply E in A as (x&X&_);contradiction. }
 destruct w;[|lia]. subst D. exfalso;refine (unmarked_root_stays h (a++ns) [] T _ eq_refl).
 exact (gplay_join _ _ _ _ _ _ _ _ _ H P).
Qed.
Lemma shift_width b C Q : linked b C Q -> NoDup Q -> length Q+load [held C]<=length C.
Proof.
 intros I N.
 assert (size:length Q<=length (filter (inside b) C)).
 { rewrite <- (map_length (rename b) (filter (inside b) C)).
   apply NoDup_incl_length;auto. intros x X;apply I in X as (y&Y&E).
   apply in_map_iff;exists y;auto. }
 pose proof (count_split (inside b) C).
 cbn [load]. destruct (held C) eqn:K;[|lia].
 apply memb_spec in K.
 assert (one:In 1 (filter (fun x=>negb (inside b x)) C)).
 { apply filter_In;split;auto;rewrite root_off;auto. }
 unfold outside_count in *. destruct (filter (fun x=>negb (inside b x)) C);[contradiction|simpl in *;lia].
Qed.
Lemma simple_step h C m D b Q :
 gmstep (tpreds (S h)) (h+3) C m D 0 ->
 NoDup Q -> linked b C Q ->
 exists F, NoDup F /\ linked b D F /\
   (F=Q \/ exists a,gmstep (tpreds h) (h+3) Q a F 0).
Proof.
 intros H N I.
 assert (R: gplay (tpreds (S h)) (h+3) C [m] 0 D).
 { eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]. }
 pose proof (restrict_play _ _ (local_feeder h b) _ _ _ _ _ R) as S0.
 destruct (reindex _ _ _ _ _ _ _ S0 (trace_inside _ _) Q N I) as (ns&z&F&P&L&T&E).
 assert (z=0) by (pose proof (single_budget b [m]);rewrite(count_all _ _ _ _ _ _ R) in H0;lia).
 subst z. exists F;split;[eapply gplay_nodup;eassumption|]. split;auto.
 pose proof (filter_length_le (fun m=>inside b (sq m)) [m]) as len.
 unfold branch_trace in L. destruct ns as [|a [|d ns]].
 - inversion P;auto.
 - right;exists a. inversion P as [|? ? ? k ? w ? act endplay];subst.
   assert (k=0) by lia;subst k. inversion endplay;subst;auto.
 - cbn [length] in L,len;lia.
Qed.

Definition visible b v := negb (inside (negb b) v).
Lemma after_merge h b C ms z D :
 gplay (tpreds (S h)) (h+3) C ms z D -> D=[] -> branch_marks (visible b) ms=0 ->
 length C<=h+3 -> forall Q, NoDup Q -> linked b C Q -> back h Q [held C].
Proof.
 intro G. induction G as [C|C m B k ms M D H R IH];intros empty paid size Q N I.
 - subst C;rewrite (empty_link _ _ _ I eq_refl);apply done;auto.
 - assert (L:length B<=h+3) by (inversion H;subst;try pose proof (del_length_le v C);cbn [length];lia).
   assert (Z:branch_marks (visible b) ms=0)
     by (destruct m;cbn [branch_marks] in paid;lia).
   destruct (Nat.eq_dec k 0) as [zero|pos].
   + subst k. destruct (Nat.eq_dec (sq m) 1) as [parent|other].
     * assert (small:gmstep (tpreds (S h)) (S h+3) C m B 0)
         by (inversion H;subst;constructor;auto;lia).
       destruct (Spare.first_bit _ _ _ _ b Q [] small parent I) as [J toggleH].
       apply (upper h Q _ [held B] toggleH);[pose proof (shift_width _ _ _ J N);lia|apply IH;auto].
     * assert (small:gmstep (tpreds (S h)) (S h+3) C m B 0)
         by (inversion H;subst;constructor;auto;lia).
       rewrite (Spare.unchanged _ _ _ _ small other).
       destruct (simple_step _ _ _ _ b Q H N I) as (F&W&J&[E|(a&G)]).
       -- subst F;apply IH;auto.
       -- apply (lower h Q _ a F G);[pose proof (shift_width _ _ _ J W);lia|apply IH;auto].
   + inversion H;subst;try contradiction.
     assert (V:inside (negb b) v=true).
     { cbn [branch_marks] in paid. unfold visible at 1 in paid. destruct (inside (negb b) v);auto;cbn in paid;lia. }
     assert (H':gmstep (tpreds (S h)) (S h+2) C (Merge v) (del v C) 1)
       by (replace (S h+2) with (h+3) by lia;exact H).
     destruct (side_only _ _ _ _ _ _ Q [] H' V I) as [J E].
     change (back h Q (nest C []));rewrite E;apply IH;auto.
Qed.

Lemma branch_price h : 36<=h<=66 -> price h=h-4.
Proof.
 intro T;unfold price.
 rewrite (proj2 (Nat.leb_gt h 4) ltac:(lia)),(proj2 (Nat.leb_gt h 35) ltac:(lia)),
 (proj2 (Nat.leb_le h 66) ltac:(lia));auto.
Qed.

Theorem no_one h w : 44<=S h<=66 -> paid_trip (S h) w 1 -> S h-4<w.
Proof.
 intros H (C&ms&down&R&P&homeplay). destruct (le_dec w (S h-4)) as [limit|];[|lia].
 destruct (prefix_to_root _ _ _ _ _ _ P ltac:(simpl;tauto) R)
   as (pre&rest&z&Q&E&_);subst ms.
 destruct (gplay_split _ _ _ _ _ _ _ P) as (a&rem&B&A&G&sum).
 inversion G as [|? ? ? k ? t ? step tail];subst.
 inversion step as [X j J fresh ready space| |];subst.
 pose proof (has_roots _ _ ready) as roots.
 destruct (paid_cut h pre a B ltac:(lia) ltac:(lia) A space roots)
   as (b&ns&marks&Y&sub&found&slot&img&bound&less&pin).
 specialize (less ltac:(lia)).
 pose proof (proj2 (prices_through_133 h ltac:(lia)) ns marks Y sub found) as low.
 rewrite branch_price in low by lia.
 assert (I:linked b (1::B) Y).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 assert (hidden:pinned h (negb b) (1::B)).
 { destruct (pin ltac:(lia) ltac:(lia)) as (xs&hiddenQ&play&linkQ).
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
 exfalso;apply (fall h ltac:(lia) 1 ltac:(lia)).
 exists ns,marks,Y,0,Y,[true]. split;auto. split;auto. split.
 - change (moves h Y [false] 0 Y [true]).
   apply (along h Y [false] [true] 0 Y [true]);[assert (K:held Y=true) by (apply memb_spec;auto);rewrite K;constructor|cbn [load];lia|constructor].
 - split;[lia|split;[reflexivity|exact home]].
Qed.
Print Assumptions no_one.

Lemma costs h w z : 44<=h<=66 -> paid_trip h w z ->
 price h<=w /\ 1<=z /\ price h+2<=w+z.
Proof.
 intros H P. pose proof (both_floors h w z ltac:(lia) P) as F.
 destruct P as (D&up&down&R&A&B).
 pose proof (proj2 (prices_through_133 h ltac:(lia)) up w D A R).
 rewrite branch_price in * by lia.
 destruct (Nat.eq_dec z 1) as [->|];[|lia].
 destruct h;[lia|]. assert (S h-4<w).
 { apply no_one;[lia|exists D,up,down;auto]. }
 lia.
Qed.

Theorem both_routes h : 44<=h<=66 ->
 paid_trip h (price h) 2 /\ paid_trip h (price h+1) 1 /\
 forall w z, paid_trip h w z -> price h<=w /\ 1<=z /\ price h+2<=w+z.
Proof.
 intro H. split.
 - destruct (realize h _ _ (two_home h H)) as (w&z&P&W&Z).
   pose proof (costs h w z H P). rewrite <- (branch_price h ltac:(lia)) in W.
   replace (price h) with w by lia. replace 2 with z by lia;exact P.
 - split;[|intros;apply costs;auto].
   destruct (realize h _ _ (five_trip h ltac:(lia))) as (w&z&P&W&Z).
   pose proof (costs h w z H P). rewrite branch_price in * by lia.
   replace (h-4+1) with w by lia. replace 1 with z by lia;exact P.
Qed.
Print Assumptions both_routes.
