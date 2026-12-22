(* The first mark comparison below half the leaves.

   Let t0, t1 and t2 be the least clean times with at most zero, one and
   two marks, on the tree of height H with a leaves and N = 2a - 1 sites.
   Three floors decide the comparison t1 - t2 <= t0 - t1:
     t0 >= 4N - 1 - 2s           (Diminish.floor_none),
     t1  = 2N - 1 + 2(2a - 2s)   (Splice.exact_time, when 3s <= 2a + 1),
     t2 >= 2N - 1 + 2(2a + 1 - 3s)  (two_marks_small, below).
   The last floor comes from the group bound of Zones.v: with two marks
   the three groups hold every site once and each marked site twice, so
   their shortages sum to at least N + 2 - 3s. The three floors give
   2 t1 = t0 + t2 at their values, so the comparison holds wherever the
   one-mark time is exact (first_comparison). Diminish.v covers
   3s >= 2a + 1.

   The one-mark time is exact when two unmarked plays one height down
   meet their floors (Splice.targets). The clean play one height down is
   built here from two first visits two heights down: visit the left
   child, visit the right child beside it, place the parent, then undo
   both visits in reverse (clean_of_reaches). The visit one height down
   is a first visit at its floor. So proved first-visit floors at two
   consecutive heights give the comparison (targets_from), and the
   floors of ReachSplit.v and VisitBridge.v give it at every height from
   about 2 * 3 * 2^(H/2 - 1) places up (first_comparison_small). *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll Gap Zones Frontier Splice Diminish ReachRoom ReachSplit.
Require VisitBridge.
Import ListNotations LastPenny Graft.

(* ---------- Two marks: three groups ---------- *)
Section Balance.
Variable s : nat.

(* Every site is in one group, and every closed group's root is passed
   up once more, so the sizes add to the sites plus the marks. *)
Lemma balance d a k x : menu s d a k x -> 2^(S d) - 1 + a <= x + k + a*s.
Proof.
 induction 1 as [|d a b i j x y L IL R IR|d a b i j x y L IL R IR].
 - cbn. lia.
 - pose proof (Nat.pow_nonzero 2 (S d) ltac:(lia)).
   rewrite (Nat.pow_succ_r' 2 (S d)). nia.
 - pose proof (Nat.pow_nonzero 2 (S d) ltac:(lia)).
   rewrite (Nat.pow_succ_r' 2 (S d)). nia.
Qed.

Lemma two_bound h : 1 <= s -> bound s h 2 (2^(S h) + 1 - 3*s).
Proof.
 intros S1 a k x M A. pose proof (balance _ _ _ _ M) as B.
 assert (Ha:a = 0 \/ a = 1 \/ a = 2) by lia.
 destruct Ha as [ -> | [ -> | -> ] ]; lia.
Qed.

Theorem two_marks_small h w m : 1 <= s -> m <= 2 ->
 gplay (tpreds h) s [] w m [1] ->
 2*(2^(S h)-1)-1 + 2*(2^(S h)+1-3*s) <= length w.
Proof.
 intros S1 M P. apply (tree_gap s h m w P).
 intros a k x R Q. exact (two_bound h S1 a k x R ltac:(lia)).
Qed.
End Balance.

(* ---------- The comparison wherever one mark is exact ---------- *)
Section Compare.
Variable h : nat.
Local Notation a := (2^(S (S h))).

Theorem first_comparison s t0 t1 t2 : targets (S h) s -> 2 <= s ->
 least (S h) s 0 t0 -> least (S h) s 1 t1 -> least (S h) s 2 t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros T S0 L0 L1 L2.
 destruct (le_lt_dec (3*s) (2*a+1)) as [Low|High].
 2:{ exact (second_mark_saves_no_more (S h) s t0 t1 t2 ltac:(lia) S0 T ltac:(lia) L0 L1 L2). }
 pose proof (floor_none (S h) s t0 L0) as A.
 pose proof (exact_one (S h) s t1 ltac:(lia) S0 T L1) as B.
 destruct L2 as [(w&k&P&K&<-) _].
 pose proof (two_marks_small s (S (S h)) w k ltac:(lia) K P) as C.
 rewrite (Nat.pow_succ_r' 2 (S (S h))) in C.
 unfold price,one_gap in B. cbv zeta in B.
 assert (P4:4<=a) by (rewrite !Nat.pow_succ_r'; pose proof (Nat.pow_nonzero 2 h ltac:(lia)); lia).
 destruct (Nat.max_spec (2*a-2*s) (a+1-s)) as [[_ E]|[_ E]]; rewrite E in B; lia.
Qed.
End Compare.

(* ---------- Building the clean play one height down ---------- *)
Lemma two_three x i j : x / 2^i = 2 -> x / 2^j = 3 -> False.
Proof.
 intros A B. destruct (Nat.le_ge_cases i j) as [L|L].
 - replace j with (i + (j-i)) in B by lia.
   rewrite Nat.pow_add_r, <- Nat.Div0.div_div, A in B by (apply Nat.pow_nonzero; lia).
   assert (2 / 2^(j-i) <= 2).
   { apply Nat.Div0.div_le_upper_bound.
     pose proof (Nat.pow_nonzero 2 (j-i) ltac:(lia)). nia. }
   lia.
 - replace i with (j + (i-j)) in A by lia.
   rewrite Nat.pow_add_r, <- Nat.Div0.div_div, B in A by (apply Nat.pow_nonzero; lia).
   destruct (i-j) as [|[|d]].
   + cbn in A. lia.
   + cbn in A. lia.
   + rewrite Nat.div_small in A;[lia|].
     rewrite !Nat.pow_succ_r'. pose proof (Nat.pow_nonzero 2 d ltac:(lia)). lia.
Qed.

Lemma left_clear h X B1 : sameb X (board 2 [] B1) ->
 (forall z, In z B1 -> tpreds h z <> []) -> clear_of h 3 X.
Proof.
 intros E V x I. apply E in I. unfold board in I. rewrite app_nil_r in I.
 apply in_map_iff in I as (z&<-&Z).
 pose proof (in_subtree (S h) h 2 (first h 2 ltac:(lia)) z (V z Z)) as D.
 apply descb_spec in D as (i&_&Di).
 destruct (descb h 3 (addr 2 z)) eqn:F;[|reflexivity].
 apply descb_spec in F as (j&_&Dj). exfalso. exact (two_three _ _ _ Di Dj).
Qed.

Lemma frame_clear h X B1 : sameb X (board 2 [] B1) ->
 (forall z, In z B1 -> tpreds h z <> []) -> clear_of h 3 (1::X).
Proof.
 intros E V x [<-|I].
 - destruct (descb h 3 1) eqn:F;[|reflexivity]. apply descb_ge in F. lia.
 - exact (left_clear h X B1 E V x I).
Qed.

Lemma at_least v z : 0 < v -> 0 < z -> v <= addr v z.
Proof.
 intros V Z. pose proof (addr_bounds v z V Z) as [B _].
 pose proof (Nat.pow_nonzero 2 (Nat.log2 z) ltac:(lia)). nia.
Qed.

(* Visit the left child, visit the right child beside it, place the
   parent, and undo both visits in reverse with the parent held. *)
Theorem clean_of_reaches h f1 f2 R1 B1 R2 B2 :
 gplay (tpreds h) f1 [] R1 0 B1 -> In 1 B1 ->
 gplay (tpreds h) f2 [] R2 0 B2 -> In 1 B2 ->
 exists w, gplay (tpreds (S h)) (S (f1+f2)) [] w 0 [1] /\
   length w = 2*(length R1 + length R2) + 1.
Proof.
 intros P1 I1 P2 I2.
 assert (A:at_level (S h) h 2) by (apply first;lia).
 assert (D:at_level (S h) h 3) by (apply first;lia).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ P1 (empty_ok h)) as [N1 T1].
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ P2 (empty_ok h)) as [N2 T2].
 pose proof (gplay_within _ _ _ _ _ _ P1 ltac:(cbn;lia)) as K1.
 pose proof (gplay_within _ _ _ _ _ _ P2 ltac:(cbn;lia)) as K2.
 (* the left visit *)
 destruct (timed _ _ _ A [] ltac:(intros x F;inversion F)
   _ _ _ _ _ P1 (proj2 (empty_ok h)) [] (NoDup_nil _) (sameb_refl _))
   as (a&X&U&E&La).
 cbn [length Nat.add] in U.
 pose proof (gplay_nodup _ _ _ _ _ _ U (NoDup_nil _)) as NX.
 assert (KX:length X <= f1).
 { pose proof (sameb_length X _ NX E) as Q. unfold board in Q.
   rewrite app_length, map_length in Q. cbn [length] in Q. lia. }
 (* the right visit beside it *)
 destruct (timed _ _ _ D X (left_clear h X B1 E T1)
   _ _ _ _ _ P2 (proj2 (empty_ok h)) X NX (sameb_refl _))
   as (b&Y&V&W&Lb).
 pose proof (gplay_nodup _ _ _ _ _ _ V NX) as NY.
 assert (KY:length Y <= f1+f2).
 { pose proof (sameb_length Y _ NY W) as Q. unfold board in Q.
   rewrite app_length, map_length in Q. lia. }
 assert (Y2:In 2 Y).
 { apply W. unfold board. apply in_or_app. right. apply E. unfold board.
   apply in_or_app. left. apply in_map_iff. exists 1. split;[apply addr_root;lia|exact I1]. }
 assert (Y3:In 3 Y).
 { apply W. unfold board. apply in_or_app. left. apply in_map_iff.
   exists 1. split;[apply addr_root;lia|exact I2]. }
 assert (Y1:~In 1 Y).
 { intro K. apply W in K. unfold board in K. apply in_app_iff in K.
   destruct K as [K|K].
   - apply in_map_iff in K as (z&K&Z).
     destruct (tpreds_cases _ _ (T2 z Z)) as [[U1 _] _].
     pose proof (at_least 3 z ltac:(lia) ltac:(lia)). lia.
   - apply E in K. unfold board in K. rewrite app_nil_r in K.
     apply in_map_iff in K as (z&K&Z).
     destruct (tpreds_cases _ _ (T1 z Z)) as [[U1 _] _].
     pose proof (at_least 2 z ltac:(lia) ltac:(lia)). lia. }
 assert (hi:2<=2^(S h)) by (rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
 assert (hi':4<=2^(S(S h))) by (rewrite Nat.pow_succ_r';lia).
 assert (place:gmstep (tpreds (S h)) (S (f1+f2)) Y (Place 1) (1::Y) 0).
 { constructor;[apply tpreds_stored;lia|exact Y1| |lia].
   destruct (tpreds_cases (S h) 1 (tpreds_stored (S h) 1 ltac:(lia))) as [_ [[_ K]|[Z _]]];[|lia].
   rewrite K. intros u [<-|[<-|[]]];right;auto. }
 (* undo the right visit with the parent and the left board held *)
 destruct (gplay_back _ _ _ _ _ _ P2 eq_refl (empty_ok _) ltac:(simpl;lia) B2 N2 (sameb_refl _))
  as (back2&C2&ok2&count2&none2).
 destruct C2 as [|x C2];[|specialize (none2 x);simpl in none2;tauto].
 assert (EZ:sameb (1::Y) (board 3 (1::X) B2)).
 { intro x. unfold board. cbn [In]. rewrite (W x). unfold board.
   rewrite !in_app_iff. cbn [In]. tauto. }
 destruct (timed _ _ _ D (1::X) (frame_clear h X B1 E T1)
   _ _ _ _ _ ok2 T2 (1::Y) (NoDup_cons _ Y1 NY) EZ) as (c&Q&Vc&Wc&Lc).
 (* undo the left visit with the parent held *)
 destruct (gplay_back _ _ _ _ _ _ P1 eq_refl (empty_ok _) ltac:(simpl;lia) B1 N1 (sameb_refl _))
  as (back1&C1&ok1&count1&none1).
 destruct C1 as [|x C1];[|specialize (none1 x);simpl in none1;tauto].
 assert (NQ:NoDup Q) by (eapply gplay_nodup;[exact Vc|exact (NoDup_cons _ Y1 NY)]).
 assert (EQ:sameb Q (board 2 [1] B1)).
 { intro x. rewrite (Wc x). unfold board. cbn [map app In].
   split.
   - intros [<-|K];[apply in_or_app;right;left;reflexivity|].
     apply E in K. unfold board in K. rewrite app_nil_r in K. apply in_or_app. left. exact K.
   - intro K. apply in_app_iff in K as [K|[<-|[]]];[|left;reflexivity].
     right. apply E. unfold board. rewrite app_nil_r. exact K. }
 destruct (timed _ _ _ A [1] (clear_one h 2 1 ltac:(lia))
   _ _ _ _ _ ok1 T1 Q NQ EQ) as (d&Q'&Vd&Wd&Ld).
 assert (Q'=[1]) by (apply just;[eapply gplay_nodup;[exact Vd|exact NQ]|exact Wd]).
 subst Q'.
 cbn [length Nat.add] in Vc, Vd.
 exists (a++b++Place 1::c++d). split.
 - refine (gplay_join _ _ _ _ _ _ _ _ _
     (Crown.more_room _ _ _ _ _ _ _ _ U)
     (gplay_join _ _ _ _ _ _ _ _ _
       (Crown.more_room _ _ _ _ _ _ _ _ V)
       (gplay_cons _ _ _ _ _ _ _ (0+0) _ place
         (gplay_join _ _ _ _ _ _ _ _ _
           (Crown.more_room _ _ _ _ _ _ _ _ Vc)
           (Crown.more_room _ _ _ _ _ _ _ _ Vd)))));lia.
 - rewrite !app_length. cbn [length]. rewrite app_length. lia.
Qed.

(* ---------- First visits at their floors ---------- *)
Definition rfloor h s := exists w B, gplay (tpreds h) s [] w 0 B /\ In 1 B /\
 length w = 2*(2^(S h)-1) - s.

(* The clean play one height down meets its floor. *)
Theorem clean_floor_from h f s : rfloor h f -> rfloor h (s-1-f) -> f <= s-1 -> 1 <= s ->
 f <= 2^(S h)-1 -> s-1-f <= 2^(S h)-1 ->
 exists L, gplay (tpreds (S h)) s [] L 0 [1] /\
  length L = 2*(2^(S (S h))-1) - 1 + 2*((2^(S (S h))-1) - s).
Proof.
 intros (R1&B1&P1&I1&L1) (R2&B2&P2&I2&L2) F S1 U1 U2.
 destruct (clean_of_reaches h f (s-1-f) R1 B1 R2 B2 P1 I1 P2 I2) as (w&P&Lw).
 replace (S (f+(s-1-f))) with s in P by lia.
 exists w. split;[exact P|].
 rewrite (Nat.pow_succ_r' 2 (S h)). rewrite Lw, L1, L2.
 pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)). lia.
Qed.

Theorem targets_from h f s : rfloor h f -> rfloor h (s-1-f) -> f <= s-1 ->
 f <= 2^(S h)-1 -> s-1-f <= 2^(S h)-1 -> rfloor (S h) (s-2) -> 4 <= s ->
 targets (S h) s.
Proof.
 intros F1 F2 F U1 U2 (R&B&P&I&LR) S4. split.
 - exact (clean_floor_from h f s F1 F2 F ltac:(lia) U1 U2).
 - exists R,B. split;[apply (Crown.more_room _ (s-2));[lia|exact P]|].
   split;[exact I|]. split.
   + exact (gplay_within _ _ _ _ _ _ P ltac:(cbn;lia)).
   + rewrite LR. rewrite (Nat.pow_succ_r' 2 (S h)) in *.
     pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)).
     replace (Nat.min (2*2^(S h)-1) (s-2)) with (s-2) by lia. lia.
Qed.

(* ---------- Proved floors for first visits ---------- *)
Lemma rfloor_reaches h s : 1 <= h -> s <= 4*2^h-1 ->
 (exists w B, gplay (tpreds (S h)) s [] w 0 B /\ In 1 B /\ length w = 2*(4*2^h-1) - s) ->
 rfloor (S h) s.
Proof.
 intros H1 U (w&B&P&I&L). exists w,B. split;[exact P|]. split;[exact I|].
 rewrite L. rewrite !Nat.pow_succ_r'. lia.
Qed.

Lemma rfloor_even h t s : 1 <= h -> S h = 2*t -> 3*2^t - 2 <= s -> s <= 4*2^h-1 ->
 rfloor (S h) s.
Proof.
 intros H1 E R RN. apply rfloor_reaches;[exact H1|exact RN|].
 pose proof (pow_pos t).
 assert (MK:2^t*2^t = 2*2^h) by (rewrite <-Nat.pow_add_r, <-Nat.pow_succ_r';f_equal;lia).
 pose proof (size t (2^t)) as Sz. rewrite Nat.pow_succ_r' in Sz.
 exact (split_reach h H1 (2^t) t ltac:(lia) MK s ltac:(lia) ltac:(lia) RN).
Qed.

Lemma rfloor_odd h t s : 1 <= h -> S h = 2*t+1 -> 2^(t+2) - 1 <= s -> s <= 4*2^h-1 ->
 rfloor (S h) s.
Proof.
 intros H1 E R RN. apply rfloor_reaches;[exact H1|exact RN|].
 pose proof (pow_pos t).
 assert (P2:2^(t+2) = 4*2^t) by (rewrite Nat.pow_add_r;cbn;lia).
 assert (MK:2^(S t)*2^t = 2*2^h) by (rewrite <-Nat.pow_add_r, <-Nat.pow_succ_r';f_equal;lia).
 rewrite Nat.pow_succ_r' in MK.
 pose proof (size t (2*2^t)) as Sz. rewrite Nat.pow_succ_r' in Sz.
 exact (split_reach h H1 (2*2^t) t ltac:(lia) MK s ltac:(lia) ltac:(lia) RN).
Qed.

Lemma rfloor_stock h s : 1 <= h <= 6 -> VisitBridge.stock h <= s -> s <= 4*2^h-1 ->
 rfloor (S h) s.
Proof.
 intros A B C. apply rfloor_reaches;[lia|exact C|].
 destruct (VisitBridge.from_visit h ltac:(lia) (VisitBridge.stock h) 0 s
   (proj1 (proj1 (VisitBridge.threshold_at h A))) B C) as [(w&k&D&P&I&K&L) _].
 assert (k=0) by lia. subst k. exists w,D. split;[exact P|]. split;[exact I|].
 rewrite L. rewrite Nat.pow_succ_r'. replace (Nat.min s (2*(2*2^h)-1)) with s by lia. lia.
Qed.

(* The least room of a proved first-visit floor at each height H >= 2:
   the searched thresholds at heights 2 to 7, then ReachSplit.v. *)
Definition best H :=
 match H with
 | 2 => 4 | 3 => 6 | 4 => 8 | 5 => 13 | 6 => 18 | 7 => 26
 | _ => if Nat.even H then 3*2^(Nat.div2 H) - 2 else 2^(Nat.div2 H + 2) - 1
 end.

Lemma best_big H : 8 <= H ->
 best H = if Nat.even H then 3*2^(Nat.div2 H) - 2 else 2^(Nat.div2 H + 2) - 1.
Proof. intro B. do 8 (destruct H as [|H];[lia|]). reflexivity. Qed.

Lemma best_ge H : 2 <= H -> 4 <= best H.
Proof.
 intro A. destruct (le_lt_dec H 7) as [L|L].
 - destruct H as [|[|[|[|[|[|[|[|H]]]]]]]];cbn;lia.
 - rewrite (best_big H ltac:(lia)).
   destruct (Nat.Even_or_Odd H) as [[t E]|[t E]].
   + replace (Nat.even H) with true by (symmetry;apply Nat.even_spec;exists t;exact E).
     rewrite E, Nat.div2_double.
     assert (T4:2^4 <= 2^t) by (apply Nat.pow_le_mono_r;[lia|]; lia). cbn in T4. lia.
   + replace (Nat.even H) with false
       by (symmetry;rewrite <-Nat.negb_odd;apply negb_false_iff;apply Nat.odd_spec;exists t;exact E).
     rewrite E, Nat.add_1_r, Nat.div2_succ_double.
     assert (T4:2^4 <= 2^(t+2)) by (apply Nat.pow_le_mono_r;[lia|]; lia). cbn in T4. lia.
Qed.

Lemma rfloor_best H s : 2 <= H -> best H <= s -> s <= 2^(S H)-1 -> rfloor H s.
Proof.
 intros H2 B U. destruct H as [|h];[lia|].
 assert (W:2^(S (S h)) = 4*2^h) by (rewrite !Nat.pow_succ_r';lia).
 rewrite W in U.
 destruct (le_lt_dec h 6) as [Small|Big].
 - apply rfloor_stock;[lia| |exact U].
   destruct h as [|[|[|[|[|[|[|h]]]]]]];cbn in B|-*;lia.
 - rewrite (best_big (S h) ltac:(lia)) in B.
   destruct (Nat.Even_or_Odd (S h)) as [[t E]|[t E]].
   + replace (Nat.even (S h)) with true in B by (symmetry;apply Nat.even_spec;exists t;exact E).
     rewrite E, Nat.div2_double in B.
     exact (rfloor_even h t s ltac:(lia) E B U).
   + replace (Nat.even (S h)) with false in B
       by (symmetry;rewrite <-Nat.negb_odd;apply negb_false_iff;apply Nat.odd_spec;exists t;exact E).
     rewrite E, Nat.add_1_r, Nat.div2_succ_double in B.
     exact (rfloor_odd h t s ltac:(lia) E B U).
Qed.

(* ---------- The comparison at every height ---------- *)
(* On the tree of height h + 2 (2^(S (S h)) leaves), in every room from
   the two floors up to half the leaves, the second mark saves no more
   than the first. HalfRoom.v covers the rooms above half the leaves. *)
Theorem first_comparison_small h s t0 t1 t2 : 2 <= h ->
 2*best h + 1 <= s -> best (S h) + 2 <= s -> s <= 2^(S h) ->
 least (S h) s 0 t0 -> least (S h) s 1 t1 -> least (S h) s 2 t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros H2 A B C L0 L1 L2.
 assert (Pw:2^(S (S h)) = 2*2^(S h)) by apply Nat.pow_succ_r'.
 pose proof (best_ge h H2) as G.
 apply (first_comparison h s t0 t1 t2);[|lia|exact L0|exact L1|exact L2].
 apply (targets_from h (best h) s).
 - apply rfloor_best;lia.
 - apply rfloor_best;lia.
 - lia.
 - lia.
 - lia.
 - apply rfloor_best;[lia|lia|lia].
 - lia.
Qed.

Print Assumptions first_comparison.
Print Assumptions clean_of_reaches.
Print Assumptions first_comparison_small.
