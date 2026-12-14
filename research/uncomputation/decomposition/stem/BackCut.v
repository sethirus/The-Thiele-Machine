From Coq Require Import List Lia Arith Bool.
Require Import ch22_toll Cut Track Mixed Release Stranded.
Import ListNotations RelativeBranch LastPennyFloor LastPennyGuard TwoGuards ReservedBranch ConfinedPlay.
Module Spare.
Lemma project_one h C m D b Q :
 gmstep (tpreds (S h)) (S h+3) C m D 0 -> occ (negb b) C=true ->
 NoDup Q -> linked b C Q ->
 exists F, NoDup F /\ linked b D F /\
   (F=Q \/ exists a,gmstep (tpreds h) (h+3) Q a F 0).
Proof.
 intros H B N I.
 assert (R: gplay (tpreds (S h)) (S h+3) C [m] 0 D).
 { eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]. }
 assert (hold: reserved (inside b) 1 C [m]).
 { cbn [reserved];split;[destruct m;auto;intro;apply opposite_reserves;exact B|exact Logic.I]. }
 pose proof (held_outside_reduces_room _ _ (local_feeder h b) _ _ _ _ _ _ R hold) as S0.
 replace (S h+3-1) with (h+3) in S0 by lia.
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

Lemma first_bit h m C D b Q u :
 gmstep (tpreds (S h)) (S h+3) C m D 0 -> sq m=1 -> linked b C Q ->
 linked b D Q /\ toggle (held Q) (nest C u) (nest D u).
Proof.
 intros step root1 I. inversion step as [X v J empty need space|X v down need|];subst;
 cbn [sq] in root1;subst v;
 assert (A:held Q=true) by (apply memb_spec;exact (image_root b C Q I (has_roots h C need b)));
 unfold nest;rewrite A;split.
 - unfold linked;cbn [filter];rewrite root_off;exact I.
 - assert (held C=false) by (apply memb_false;exact empty).
   rewrite H;apply near.
 - unfold linked;change (BoardFolding.image (rename b) (branch_board (inside b) (del 1 C)) Q).
   rewrite filtered_del,root_off;exact I.
 - assert (held C=true) by (apply memb_spec;exact down).
   assert (held (del 1 C)=false) by (apply memb_false;intro J;apply in_del in J;tauto).
   rewrite H,H0;apply near.
Qed.

Lemma unchanged h C m D : gmstep (tpreds (S h)) (S h+3) C m D 0 ->
 sq m<>1 -> held C=held D.
Proof.
 intros H. inversion H;subst;unfold held;cbn [sq];intros V;symmetry.
 - apply TriangleFive.add_member;auto.
 - apply TriangleFive.lift_member;auto.
Qed.

End Spare.
Definition pinned h b C :=
 exists a B, gplay (tpreds h) (h+3) [1] a 0 B /\ linked b C B.
Lemma present h b C : 6<=h -> pinned h b C -> occ b C=true.
Proof.
 intros T (a&B&P&I). pose proof (unmarked_root_stays _ _ _ T P).
 destruct (occ b C) eqn:E;auto;exfalso;apply H.
 destruct B as [|x l];auto. exfalso;assert (J:In x (x::l)) by (left;auto).
 apply I in J as (v&V&_). rewrite (filtered_empty _ _ E) in V;contradiction.
Qed.
Lemma pinned_step h b C m D :
 pinned h b C -> gmstep (tpreds (S h)) (S h+3) C m D 0 ->
 occ (negb b) C=true -> pinned h b D.
Proof.
 intros (a&Q&P&I) H R.
 assert (N:NoDup Q) by (eapply gplay_nodup;[exact P|constructor;[simpl;tauto|constructor]]).
 destruct (Spare.project_one h C m D b Q H R N I) as (F&ND&J&[eq|(x&step)]).
 - subst F;exists a,Q;auto.
 - exists (a++[x]),F;split;auto. eapply (gplay_join h (h+3) [1] a 0 Q [x] 0 F);[exact P|].
   eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor].
Qed.
Lemma empty_link b C Q : linked b C Q -> occ b C=false -> Q=[].
Proof.
 intros I E;destruct Q as [|x l];auto;exfalso;assert (J:In x (x::l)) by (left;auto).
 apply I in J as (v&V&_);rewrite (filtered_empty _ _ E) in V;contradiction.
Qed.
Lemma lit_zero C u : ~lit C u -> load (nest C u)=0.
Proof.
 unfold lit,nest;cbn [load];destruct (held C);intuition lia.
Qed.
Lemma right_off h b C u Q : 5<=h -> back (S h) C u ->
 linked b C Q -> occ b C=false -> back h Q (nest C u).
Proof.
 intros T R I O. rewrite (empty_link _ _ _ I O).
 apply done;[apply lit_zero;intro A|auto].
 pose proof (both_side _ b (must_hold_both h C u T R A));congruence.
Qed.
Lemma last_left h b C u Q : 5<=h -> back (S h) C u ->
 occ (negb b) C=false -> (6<=h -> pinned h (negb b) C) -> back h Q (nest C u).
Proof.
 intros T R E B. apply done.
 - apply lit_zero;intro A. pose proof (both_side _ (negb b) (must_hold_both h C u T R A));congruence.
 - destruct (le_dec 6 h);[|left;lia]. pose proof (present _ _ _ l (B l));congruence.
Qed.
Lemma root_side h b m C D :
 gmstep (tpreds (S h)) (S h+3) C m D 0 -> sq m=1 ->
 occ b C=true -> occ b D=true.
Proof.
 intros P E O. apply existsb_exists in O as (v&V&I).
 apply existsb_exists;exists v;split;auto.
 inversion P;subst;cbn [sq] in E.
 - right;auto.
 - apply in_del;split;auto. intro X;rewrite X,E,root_off in I;discriminate.
Qed.
Theorem return_cut h b C u : 5<=h -> back (S h) C u ->
 (6<=h -> pinned h (negb b) C) ->
 forall Q,NoDup Q -> linked b C Q -> back h Q (nest C u).
Proof.
 intros T G. induction G as [C u Z small|C u m D H size R IH|C u v M size R IH];
 intros pin Q N I.
 - destruct small as [|EQ];[lia|subst C].
   rewrite (empty_link _ _ _ I eq_refl);apply done;[exact Z|auto].
 - destruct (occ b C) eqn:A.
   2:{ apply (right_off h b C u Q T (lower _ _ _ _ _ H size R) I A). }
   destruct (occ (negb b) C) eqn:F.
   2:{ apply (last_left h b C u Q T (lower _ _ _ _ _ H size R) F pin). }
   assert (new:6<=h -> pinned h (negb b) D).
   { intro L;apply (pinned_step _ _ _ _ _ (pin L) H);rewrite negb_involutive;auto. }
   destruct (Nat.eq_dec (sq m) 1) as [root1|other].
   + destruct (Spare.first_bit _ _ _ _ b Q u H root1 I) as [J tick].
     apply (upper h Q _ (nest D u) tick);[|apply IH;auto].
     pose proof (held_width _ _ _ u J N (root_side _ _ _ _ _ H root1 F));lia.
   + assert (eq:nest C u=nest D u) by (unfold nest;rewrite (Spare.unchanged _ _ _ _ H other);auto).
     rewrite eq. destruct (occ (negb b) D) eqn:F'.
     2:{ apply (last_left h b D u Q T R F' new). }
     destruct (Spare.project_one h C m D b Q H F N I) as (E&W&J&[U|(a&step)]).
     * subst E;apply IH;auto.
     * apply (lower h _ _ a E step);[pose proof (held_width _ _ _ u J W F');lia|apply IH;auto].
 - destruct (occ (negb b) C) eqn:F.
   + apply (upper h Q _ (nest C v));[apply far;exact M|pose proof (held_width _ _ _ v I N F);lia|apply IH;auto].
   + apply (last_left h b C u Q T (upper _ _ _ _ M size R) F pin).
Qed.
Print Assumptions return_cut.
