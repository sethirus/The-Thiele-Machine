(* Preserve the number of moves as well as the mark count in
   ch22_toll.Graft.replay. Here every simulated move costs one tick. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier.
Import ListNotations LastPenny Graft.
Section Insert.
Variables h k v:nat.
Hypothesis level:at_level h k v.
Variable frame:list nat.
Hypothesis apart:clear_of k v frame.
Local Notation board := (Graft.board v frame).
Local Notation local_in := (Graft.member h k v level frame apart).
Local Notation local_cover := (Graft.guarded h k v level frame apart).
Local Notation local_remove := (Graft.subtract h k v level frame apart).
Theorem timed sp C ms w D : gplay (tpreds k) sp C ms w D ->
 (forall x,In x C -> tpreds k x<>[]) -> forall X,
 NoDup X -> sameb X (board C) ->
 exists ns Q, gplay (tpreds h) (length frame+sp) X ns w Q /\ sameb Q (board D) /\ length ns=length ms.
Proof.
 intro G;induction G as [C|C m B a ms w D step moves IH];intros stored X nd eq.
 - exists [],X;split;[constructor|auto].
 - assert (next:exists n Y,gmstep (tpreds h) (length frame+sp) X n Y a /\ sameb Y (board B)).
   { destruct step as [C x valid fresh ready space|C x I ready|C x I missing].
     - exists (Place (addr v x)),(addr v x::X);split.
       + constructor.
         * apply (at_level_stored _ _ _ (nested_level _ _ _ level _ valid)).
         * rewrite (eq _),(local_in C x valid);auto.
         * intros u U;rewrite (feeder _ _ _ level _ valid) in U;apply in_map_iff in U as [z [<- Z]].
           apply (local_cover C X x z valid Z eq),ready,Z.
         * pose proof (sameb_length _ _ nd eq);unfold Graft.board in H;rewrite app_length,map_length in H;lia.
       + intro y;cbn [Graft.board map app In];change (addr v x=y \/ In y X <-> addr v x=y \/ In y (board C));rewrite (eq y);tauto.
     - pose proof(stored _ I) as valid. exists (Unplace (addr v x)),(del (addr v x) X);split;[|apply local_remove;auto].
       constructor;[apply eq,local_in;auto|]. intros u U;rewrite (feeder _ _ _ level _ valid) in U;
       apply in_map_iff in U as [z [<- Z]];apply (local_cover C X x z valid Z eq),ready,Z.
     - pose proof(stored _ I) as valid. exists (Merge (addr v x)),(del (addr v x) X);split;[|apply local_remove;auto].
       constructor;[apply eq,local_in;auto|]. destruct missing as (z&Z&absent);exists (addr v z);split.
       + rewrite (feeder _ _ _ level _ valid);apply in_map;auto.
       + rewrite (local_cover C X x z valid Z eq);auto. }
   destruct next as (n&Y&action&rep).
   assert (storedB:forall x,In x B -> tpreds k x<>[]) by (destruct step;intros y Hm;
     [destruct Hm as [<-|I];auto|apply in_del in Hm;apply stored;tauto|apply in_del in Hm;apply stored;tauto]).
   assert (ndY:NoDup Y) by (destruct action;[constructor;auto|apply NoDup_filter;auto|apply NoDup_filter;auto]).
   destruct (IH storedB _ ndY rep) as (ns&Q&rest&fin&time).
   exists (n::ns),Q;split;[econstructor;eassumption|]. split;[exact fin|simpl;congruence].
Qed.
End Insert.

Lemma clear_one k v x : x<v -> clear_of k v [x].
Proof.
 intros H y [<-|[]]. destruct (descb k v x) eqn:E;auto.
 apply descb_spec in E as (j&_&J).
 assert (W:2^j<>0) by (apply Nat.pow_nonzero;lia).
 assert (x/2^j<=x) by (apply Nat.Div0.div_le_upper_bound;nia). lia.
Qed.

Lemma just C v : NoDup C -> sameb C [v] -> C=[v].
Proof.
 intros D E. pose proof (sameb_length C [v] D E).
 destruct C as [|x l].
 - specialize (E v);simpl in E;tauto.
 - destruct l;[|simpl in H;lia]. specialize (E x);simpl in E;intuition congruence.
Qed.

Lemma empty_ok h : tidy h [].
Proof. split;[constructor|contradiction]. Qed.

Lemma first h v : 2<=v<=3 -> at_level (S h) h v.
Proof. intro V;exists 1;split;[lia|simpl;lia]. Qed.

(* Keep the left answer at 2. Run the right child in the remaining
   places. At the turn, place 1 then lift 2 for one mark. Return
   on the right with 1 now occupying the place formerly occupied by 2. *)
Theorem splice h r L R B :
 0<h ->
 gplay (tpreds h) (S (S r)) [] L 0 [1] ->
 gplay (tpreds h) (S r) [] R 0 B -> In 1 B -> length B<=r ->
 exists w, gplay (tpreds (S h)) (S (S r)) [] w 1 [1] /\
           length w=length L+2*length R+2.
Proof.
 intros H P Q I J.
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
 assert (low:forall x,In x (map (addr 3) B) -> 3<=x).
 { intros x K. apply in_map_iff in K as (z&<-&Z).
   destruct (tpreds_cases _ _ (T z Z)) as [[U1 _] _].
   pose proof (addr_bounds 3 z ltac:(lia) ltac:(lia)).
   assert (2^Nat.log2 z<>0) by (apply Nat.pow_nonzero;lia). nia. }
 assert (Y2:In 2 Y) by (apply W;unfold board;apply in_or_app;right;left;auto).
 assert (Y3:In 3 Y).
 { apply W;unfold board;apply in_or_app;left;apply in_map_iff. exists 1;auto. }
 assert (Y1:~In 1 Y).
 { intro K. apply W in K. unfold board in K. apply in_app_iff in K.
   destruct K as [K|[K|[]]];[specialize (low 1 K)|];lia. }
 assert (Y4:~In 4 Y).
 { intro K. apply W in K. unfold board in K. apply in_app_iff in K.
   destruct K as [K|[K|[]]];[|lia].
   apply in_map_iff in K as (z&K&Z).
   destruct (tpreds_cases _ _ (T z Z)) as [[U1 _] _].
   destruct (Nat.eq_dec z 1);[subst;discriminate|].
   destruct (Nat.eq_dec z 2);[subst;discriminate|].
   pose proof (strict 3 2 z ltac:(lia)) as B1.
   change (6 < addr 3 z) in B1. lia. }
 assert (hi:2<2^(S h)).
 { rewrite Nat.pow_succ_r by lia. pose proof (Nat.pow_gt_1 2 h ltac:(lia) ltac:(lia));lia. }
 assert (hi':4<2^(S(S h))) by (rewrite Nat.pow_succ_r by lia;lia).
 assert (place:gmstep (tpreds (S h)) (S (S r)) Y (Place 1) (1::Y) 0).
 { constructor;[apply tpreds_stored;lia|exact Y1| |].
   - destruct (tpreds_cases (S h) 1 (tpreds_stored (S h) 1 ltac:(lia))) as [_ [[_ K]|[Z _]]];[|lia].
     rewrite K. intros u [<-|[<-|[]]];right;auto.
   - pose proof (sameb_length Y _ NY W) as bound.
     unfold board in bound. rewrite app_length,map_length in bound. cbn [length] in bound;lia. }
 set (Z:=del 2 (1::Y)).
 assert (lift:gmstep (tpreds (S h)) (S (S r)) (1::Y) (Merge 2) Z 1).
 { apply gmstep_merge;[right;auto|]. exists 4.
   destruct (tpreds_cases (S h) 2 (tpreds_stored (S h) 2 ltac:(lia))) as [_ [[_ K]|[M _]]];[|lia].
   rewrite K. split;[left;auto|].
   unfold covered. pose proof (tpreds_stored (S h) 4 ltac:(lia)).
   cbn [In]. intuition congruence. }
 assert (NZ:NoDup Z).
 { unfold Z,del. apply NoDup_filter. constructor;auto. }
 assert (WZ:sameb Z (board 3 [1] B)).
 { intros x. unfold Z. rewrite in_del. cbn [In]. rewrite (W x). unfold board.
   rewrite !in_app_iff. cbn [In].
   destruct (in_dec Nat.eq_dec x (map (addr 3) B)) as [K|K].
   - specialize (low x K);intuition lia.
   - intuition congruence. }
 destruct (gplay_back _ _ _ _ _ _ Q eq_refl (empty_ok _) ltac:(simpl;lia) B N (sameb_refl _))
  as (back&C&back_ok&count&none).
 destruct C as [|x C];[|specialize (none x);simpl in none;tauto].
 destruct (timed _ _ _ D [1] (clear_one h 3 1 ltac:(lia))
   _ _ _ _ _ back_ok T Z NZ WZ) as (c&Y'&Rev&Done&L').
 cbn [length Nat.add] in Rev.
 assert (Y'=[1]) by (apply just;[eapply gplay_nodup;[exact Rev|exact NZ]|exact Done]).
 subst Y'.
 assert (End:gplay (tpreds (S h)) (S (S r)) Y (Place 1::Merge 2::c) 1 [1]).
 { exact (gplay_cons _ _ _ _ _ _ _ (1+0) _ place
             (gplay_cons _ _ _ _ _ _ _ _ _ lift Rev)). }
 exists (a++b++Place 1::Merge 2::c). split.
 - exact (gplay_join _ _ _ _ _ _ _ _ _ U (gplay_join _ _ _ _ _ _ _ _ _ V End)).
 - rewrite !app_length. cbn [length]. lia.
Qed.
Print Assumptions splice.

(* Equalities required of the two smaller jobs. The visit leaves
   two spaces for the two roots at the cut. No order is assumed for
   competing clean plays, which may interleave their two branches. *)
Definition targets h s :=
 let n:=2^(S h)-1 in
 (exists L, gplay (tpreds h) s [] L 0 [1] /\
     length L=2*n-1+2*(n-s)) /\
 (exists R B, gplay (tpreds h) (s-1) [] R 0 B /\ In 1 B /\
     length B<=s-2 /\ length R=2*n - Nat.min n (s-2)).

Definition price h s :=
 let a:=2^h in 2*(2*a-1)-1+2*one_gap a s.
Definition optimal h s :=
 (exists w m, gplay (tpreds h) s [] w m [1] /\ m<=1 /\ length w=price h s) /\
 (forall w m, gplay (tpreds h) s [] w m [1] -> m<=1 -> price h s <= length w).

Theorem exact_time h s : 0<h -> 2<=s -> targets h s -> optimal (S h) s.
Proof.
 intros H S0 [[L [P C]] (R&B&Q&I&J&V)]. split.
 - destruct s as [|[|r]];try lia.
   replace (S (S r)-1) with (S r) in Q by lia.
   replace (S (S r)-2) with r in J by lia.
   destruct (splice h r L R B H P Q I J) as [w [A W]].
   exists w,1. split;[exact A|]. split;[lia|].
   rewrite W,C,V. apply splice_time;[apply Nat.pow_gt_1;lia|lia].
 - intros w m P1 M. exact (complete_tree h s w m P1 M).
Qed.

Lemma first_level s : 3<=s -> optimal 1 s.
Proof.
 intro S0. split.
 - assert (E:CountedPlays.replay (tpreds 1) 3 [] [2;3;1;3;2]=Some (0,[1]))
     by (vm_compute;reflexivity).
   destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&W).
   exists w,0. split;[exact (Crown.more_room _ _ _ _ _ _ _ S0 P)|].
   split;[lia|]. rewrite W. unfold price,one_gap;cbv zeta;rewrite Nat.pow_1_r;cbn [length];lia.
 - intros w m P M. exact (complete_tree 0 s w m P M).
Qed.
Print Assumptions exact_time.
Print Assumptions first_level.
