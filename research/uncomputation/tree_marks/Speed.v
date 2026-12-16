(* How many paid lifts are needed to clean without a repeated placement? *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Splice Zones.
Import ListNotations LastPenny Graft.

(* A group passes at most s-1 fresh sites per paid lift, plus the
   unfinished group. Keep the s-1 coefficient without rounded division. *)
Lemma area s h a k x : 1<=s -> menu s h a k x ->
  2^(S h) + a <= k + s*a + x + 1.
Proof.
 intros G H. induction H.
 - simpl;lia.
 - rewrite Nat.pow_succ_r by lia. rewrite Nat.mul_add_distr_l. lia.
 - rewrite Nat.pow_succ_r by lia.
   rewrite !Nat.mul_add_distr_l,Nat.mul_1_r. lia.
Qed.

Theorem necessary s h m w :
 1<=s -> gplay (tpreds h) s [] w m [1] -> length w=2*(2^(S h)-1)-1 ->
 2^(S h) + m <= s*(m+1)+1.
Proof.
 intros S0 P Q. destruct (le_dec (2^S h+m) (s*(m+1)+1));auto.
 assert (Z:bound s h m 1).
 { intros a k x H M. pose proof (area _ _ _ _ _ S0 H).
   rewrite Nat.mul_add_distr_l,Nat.mul_1_r in n. nia. }
 pose proof (tree_gap _ _ _ _ P 1 Z). lia.
Qed.

(* A full tree fits. Place from largest label to smallest and then lift
   in increasing order, stopping with the root alone. *)
Section Full.
Variables h s:nat.
Local Notation end_ := (2^(S h)).
Hypothesis enough:end_ <= s+1.
Lemma ready v n : 1<=v -> v+S n=end_ ->
 forall u, In u (tpreds h v) -> covered (tpreds h) (seq (S v) n) u.
Proof.
 intros V N u U.
 destruct (tpreds_cases h v (tpreds_stored h v ltac:(lia))) as [_ [[A F]|[B F]]].
 - rewrite F in U. right. assert (2^S h=2*2^h) by (rewrite Nat.pow_succ_r;lia). apply in_seq. destruct U as [<-|[<-|[]]];lia.
 - rewrite F in U. destruct U as [<-|[]]. left. reflexivity.
Qed.
Lemma build n : forall v, 1<=v -> v+n=end_ ->
 exists w, gplay (tpreds h) s [] w 0 (seq v n) /\ length w=n.
Proof.
 induction n;intros v V K.
 - exists [];split;[constructor|auto].
 - destruct (IHn (S v) ltac:(lia) ltac:(lia)) as [w [P L]].
   assert (Z:gmstep (tpreds h) s (seq (S v) n) (Place v) (seq v (S n)) 0).
   { constructor;[apply tpreds_stored;lia|rewrite in_seq;lia|apply ready;auto|rewrite seq_length;lia]. }
   exists (w++[Place v]). split.
   + eapply (gplay_join _ _ _ _ 0 _ _ 0 _);[exact P|].
     exact (gplay_cons _ _ _ _ _ _ _ 0 _ Z (gplay_nil _ _ _)).
   + rewrite app_length;simpl;lia.
Qed.

Lemma clear n : forall v, 2<=v -> v+n=end_ ->
 exists w, gplay (tpreds h) s (1::seq v n) w 0 [1] /\ length w=n.
Proof.
 induction n;intros v V K.
 - exists [];split;[constructor|auto].
 - destruct (IHn (S v) ltac:(lia) ltac:(lia)) as [w [P L]].
   assert (B:del v (1::seq v (S n))=1::seq (S v) n).
   { assert (F:(1=?v)=false) by (apply Nat.eqb_neq;lia).
     unfold del. cbn [seq filter]. rewrite F,Nat.eqb_refl. cbn [negb].
     f_equal. apply del_notin. rewrite in_seq;lia. }
   assert (Z:gmstep (tpreds h) s (1::seq v (S n)) (Unplace v) (1::seq (S v) n) 0).
   { rewrite <- B. constructor;[right;left;auto|].
     intros u U. destruct (ready v n ltac:(lia) K u U);[left|right;right;right];auto. }
   exists (Unplace v::w). split;[exact (gplay_cons _ _ _ _ _ _ _ 0 _ Z P)|simpl;lia].
Qed.
End Full.

Definition fast h s m :=
 exists w, gplay (tpreds h) s [] w m [1] /\ length w=2*(2^(S h)-1)-1.
Lemma full h s : 2^S h<=s+1 -> fast h s 0.
Proof.
 intro A. assert (B:2<=2^S h) by (apply Nat.pow_gt_1;lia).
 destruct (build h s A (S (2^S h-2)) 1 ltac:(lia) ltac:(lia)) as (u&P&L).
 destruct (clear h s A (2^S h-2) 2 ltac:(lia) ltac:(lia)) as (v&Q&K).
 exists (u++v). split;[exact (gplay_join _ _ _ _ _ _ _ _ _ P Q)|rewrite app_length;lia].
Qed.

Lemma merge_pair h r Y :
 0<h -> 0<r -> NoDup Y -> sameb Y [3;2] ->
 gplay (tpreds (S h)) (S (S r)) Y [Place 1; Merge 2; Merge 3] 2 [1].
Proof.
 intros H R N W.
 assert (B:2<2^S h).
 { rewrite Nat.pow_succ_r by lia. pose proof (Nat.pow_gt_1 2 h ltac:(lia) ltac:(lia));lia. }
 assert (C:6<2^S (S h)) by (rewrite !Nat.pow_succ_r by lia;pose proof (Nat.pow_gt_1 2 h ltac:(lia) ltac:(lia));lia).
 assert (D:2^S h<>3) by (rewrite Nat.pow_succ_r by lia;lia).
 assert (kids:forall v, 1<=v<=3 -> tpreds (S h) v=[2*v;2*v+1]).
 { intros v V. destruct (tpreds_cases (S h) v (tpreds_stored (S h) v ltac:(lia))) as [_ [[_ K]|[Z _]]];auto;lia. }
 assert (absent:forall v,1<=v<2^S(S h) -> tpreds (S h) v<>[]).
 { intros. apply tpreds_stored;lia. }
 pose proof (sameb_length Y _ N W) as L. simpl in L.
 assert (T:Y=[2;3] \/ Y=[3;2]).
 { assert (A:In 2 Y) by (apply W;simpl;auto). assert (F:In 3 Y) by (apply W;simpl;auto).
   destruct Y as [|x [|y [|z Y]]];simpl in L;try lia;[contradiction|simpl in A,F;intuition congruence|].
   destruct A as [A|[A|[]]],F as [F|[F|[]]];subst;auto;congruence. }
 destruct T;subst Y.
 all: refine (gplay_cons _ _ _ (Place 1) _ 0 _ 2 _ _ _);
       [apply gmstep_place;[apply absent;lia|simpl;intuition congruence|
        rewrite kids by lia;intros u U;right;simpl in *;intuition congruence|simpl;lia]|].
 all: refine (gplay_cons _ _ _ (Merge 2) _ 1 _ 1 _ _ _);
       [apply gmstep_merge;[simpl;auto|exists 4;rewrite kids by lia;split;
       [simpl;auto|unfold covered;pose proof (absent 4 ltac:(lia));cbn [In];intuition congruence]]|].
 all: change (gplay (tpreds (S h)) (S (S r)) [1;3] [Merge 3] 1 [1]);
       refine (gplay_cons _ _ _ (Merge 3) _ 1 _ 0 _ _ _);
       [apply gmstep_merge;[simpl;auto|exists 6;rewrite kids by lia;split;
       [simpl;auto|unfold covered;pose proof (absent 6 ltac:(lia));cbn [In];intuition congruence]]|constructor].
Qed.

Lemma pair_fast h r p q : 0<h -> 0<r ->
 fast h (S (S r)) p -> fast h (S r) q -> fast (S h) (S (S r)) (p+(q+2)).
Proof.
 intros H R (u&P&L) (v&Q&K).
 assert (A:at_level (S h) h 2) by (apply first;lia).
 assert (D:at_level (S h) h 3) by (apply first;lia).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ Q (empty_ok h)) as [N T].
 destruct (timed _ _ _ A [] ltac:(intros x F;inversion F)
   _ _ _ _ _ P (proj2 (empty_ok h)) [] (NoDup_nil _) (sameb_refl _))
   as (a&X&U&E&F).
 change (sameb X [2]) in E.
 assert (X=[2]) by (eapply just;[eapply gplay_nodup;[exact U|constructor]|auto]).
 subst X. cbn [length Nat.add] in U.
 assert (N2:NoDup [2]) by (constructor;[simpl;tauto|constructor]).
 destruct (timed _ _ _ D [2] (clear_one h 3 2 ltac:(lia))
   _ _ _ _ _ Q (proj2 (empty_ok h)) [2] N2 (sameb_refl _))
   as (b&Y&V&W&G).
 cbn [length Nat.add] in V.
 pose proof (gplay_nodup _ _ _ _ _ _ V N2) as NY.
 change (sameb Y [3;2]) in W.
 exists (a++b++[Place 1;Merge 2;Merge 3]). split.
 - exact (gplay_join _ _ _ _ _ _ _ _ _ U (gplay_join _ _ _ _ _ _ _ _ _ V
     (merge_pair h r Y H R NY W))).
 - rewrite !app_length. cbn [length]. rewrite (Nat.pow_succ_r 2 (S h)) by lia.
   pose proof (Nat.pow_gt_1 2 (S h) ltac:(lia) ltac:(lia)). lia.
Qed.

(* The left call has the full stock. The right call has one place
   fewer. In the weighted budget d=3*s-2*h, this means d+2 and d-1.
   Twice the reciprocal of d covers both reciprocals for d>=4. *)
Lemma split_bound d b u v :
 4<=d -> u*(d+2)<=b -> v*(d-1)<=b -> (u+v)*d<=2*b.
Proof.
 intros D L R.
 assert (A:=Nat.mul_le_mono_r _ _ (d-1) L).
 assert (B:=Nat.mul_le_mono_r _ _ (d+2) R).
 replace (d-1) with (Nat.pred d) in * by lia.
 destruct d;[lia|]. cbn [Nat.pred] in *.
 apply Nat.mul_le_mono_pos_r with (p:=(S d+2)*d);nia.
Qed.

Lemma construct h : forall s, h+2<=s -> s<2^(S(S h)) ->
 exists m, fast h s m /\ (m+2)*(3*s-2*h)<=24*2^h.
Proof.
 induction h as [|h IH];intros s R A.
 - exists 0. split;[apply full|];simpl in *;lia.
 - destruct (le_dec (2^S(S h)) (s+1)) as [F|F].
   + exists 0. split;[apply full;auto|].
     rewrite (Nat.pow_succ_r 2 (S(S h))) in A by lia.
     rewrite (Nat.pow_succ_r 2 (S h)) in A by lia. lia.
   + assert (H:0<h) by (destruct h;[simpl in *;lia|lia]).
     destruct s as [|[|r]];try lia.
     destruct (IH (S (S r)) ltac:(lia) ltac:(lia)) as (p&P&L).
     destruct (IH (S r) ltac:(lia) ltac:(lia)) as (q&Q&K).
     exists (p+(q+2)). split;[apply pair_fast;auto;lia|].
     replace (p+(q+2)+2) with (p+2+(q+2)) by lia.
     rewrite (Nat.pow_succ_r 2 h) by lia.
     replace (24*(2*2^h)) with (2*(24*2^h)) by lia.
     apply split_bound;[lia| |].
     * replace (3*S (S r)-2*S h+2) with (3*S (S r)-2*h) by lia. exact L.
     * replace (3*S (S r)-2*S h-1) with (3*S r-2*h) by lia. exact K.
Qed.

(* Uniform constants, also when stock is minimal. Exclude the full
   board, where the answer is zero. *)
Theorem order_of_growth h s : h+2<=s -> s+1<2^S h ->
 (forall m, fast h s m -> 2^h<=m*s) /\
 (exists m, fast h s m /\ m*s<=24*2^h).
Proof.
 intros R A. split.
 - intros m (w&P&Q).
   pose proof (necessary s h m w ltac:(lia) P Q) as L.
   assert (0<m) by (destruct m;nia).
   rewrite Nat.pow_succ_r in L by lia. nia.
 - destruct (construct h s R ltac:(rewrite Nat.pow_succ_r by lia;lia)) as (m&P&Q).
   exists m. split;[auto|]. eapply Nat.le_trans;[|exact Q]. apply Nat.mul_le_mono;lia.
Qed.
Print Assumptions necessary.
Print Assumptions full.
Print Assumptions pair_fast.
Print Assumptions order_of_growth.
