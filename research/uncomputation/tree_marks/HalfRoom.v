(* Clean plays with marks on a complete binary tree when the room
   lies between half the leaves and the number of leaves. The tree
   has height S (S d), its two children have 2q-1 nodes and its
   grandchildren q-1 nodes, where q = 2^(S d). *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Zones Frontier Splice LeafDrop Diminish.
Import ListNotations LastPenny Graft.

Lemma two n : 2^(S n)=2*2^n /\ 1<=2^n.
Proof. split;[apply Nat.pow_succ_r'|apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia]. Qed.

Section Lower.
Variable s:nat.

Lemma menu_pos d a k x : menu s d a k x -> 1<=k.
Proof. intro M;induction M;lia. Qed.

Lemma menu_zero d a k x : menu s d a k x -> a=0 -> k=2^(S d)-1 /\ x=0.
Proof.
 intro M;induction M;intro E;[simpl;lia| |lia].
 assert (a=0) by lia. assert (b=0) by lia.
 destruct (IHM1 H) as [-> ->],(IHM2 H0) as [-> ->].
 pose proof (two (S d)). lia.
Qed.

Lemma menu_full d k x : menu s d 0 k x -> k=2^(S d)-1 /\ x=0.
Proof. intro M;exact (menu_zero _ _ _ _ M eq_refl). Qed.

Lemma menu_le d a k x : menu s d a k x -> k<=2^(S d)-1.
Proof.
 intro M;induction M;[simpl;lia| |].
 - pose proof (two (S d)). lia.
 - pose proof (two (S d)). lia.
Qed.

Lemma menu_small d a k x : menu s d a k x -> 2^(S d)-1<=s -> x=0.
Proof.
 intro M;induction M;intro R;[auto| |].
 - pose proof (two (S d)). rewrite IHM1,IHM2 by lia. lia.
 - pose proof (two (S d)).
   pose proof (menu_le _ _ _ _ M1). pose proof (menu_le _ _ _ _ M2).
   rewrite IHM1,IHM2 by lia. lia.
Qed.

(* One mark in a child: either the child stays open around a grandchild
   that closes for free, or the child closes whole. *)
Lemma menu_one_gen e a k x : menu s e a k x -> forall d, e=S d -> a=1 -> 2^(S d)-1<=s ->
 (2^(S d)+1<=k /\ x=0) \/ (k=1 /\ x=2^(S (S d))-1-s).
Proof.
 intros M d Ee Ea R. pose proof (two (S d)) as T1. pose proof (two d) as T0.
 destruct M as [|e a b i j x y A B|e a b i j x y A B];[discriminate| |];
 injection Ee as ->.
 - left. destruct a as [|[|a]];[|destruct b;[|lia]|lia].
   + assert (b=1) by lia;subst b. destruct (menu_full _ _ _ A) as [-> ->].
     pose proof (menu_pos _ _ _ _ B). rewrite (menu_small _ _ _ _ B) by lia. lia.
   + destruct (menu_full _ _ _ B) as [-> ->]. pose proof (menu_pos _ _ _ _ A).
     rewrite (menu_small _ _ _ _ A) by lia. lia.
 - right. assert (a=0) by lia. assert (b=0) by lia. subst a b.
   destruct (menu_full _ _ _ A) as [-> ->],(menu_full _ _ _ B) as [-> ->]. lia.
Qed.

(* One mark in a child: either the child stays open around a grandchild
   that closes for free, or the child closes whole. *)
Lemma menu_one d k x : menu s (S d) 1 k x -> 2^(S d)-1<=s ->
 (2^(S d)+1<=k /\ x=0) \/ (k=1 /\ x=2^(S (S d))-1-s).
Proof. intros M R. exact (menu_one_gen _ _ _ _ M d eq_refl eq_refl R). Qed.
End Lower.

(* The excess over the floor, by the number of marks. *)
Definition half_excess d s m :=
 let q:=2^(S d) in
 let u:=2*q-1-s in let v:=2*q+1-s in let w:=q+3-s in
 match m with
 | 0 => 4*q-1-s
 | 1 => u+v
 | 2 => Nat.min v (u+w)
 | 3 => w
 | _ => 0
 end.

Theorem half_bound d s m : 1<=d -> 2^(S d)+1<=s -> s<=2^(S (S d)) ->
 bound s (S (S d)) m (half_excess d s m).
Proof.
 intros D L R. apply combine;[lia|].
 assert (Q:4<=2^(S d)).
 { change 4 with (2^2). apply Nat.pow_le_mono_r;lia. }
 pose proof (two (S d)) as T2. destruct T2 as [T2 _]. rewrite T2 in R.
 intros a b i j x y A B M.
 assert (G:2^(S d)-1<=s) by lia.
 assert (FA:a=0 -> i=2*2^(S d)-1 /\ x=0).
 { intros ->. destruct (menu_full _ _ _ _ A). pose proof (two (S d)). lia. }
 assert (FB:b=0 -> j=2*2^(S d)-1 /\ y=0).
 { intros ->. destruct (menu_full _ _ _ _ B). pose proof (two (S d)). lia. }
 assert (OA:a=1 -> (2^(S d)+1<=i /\ x=0) \/ (i=1 /\ x=2*2^(S d)-1-s)).
 { intros ->. pose proof (two (S d)). replace (2*2^(S d)) with (2^(S (S d))) by lia. apply menu_one;auto. }
 assert (OB:b=1 -> (2^(S d)+1<=j /\ y=0) \/ (j=1 /\ y=2*2^(S d)-1-s)).
 { intros ->. pose proof (two (S d)). replace (2*2^(S d)) with (2^(S (S d))) by lia. apply menu_one;auto. }
 pose proof (menu_pos _ _ _ _ _ A). pose proof (menu_pos _ _ _ _ _ B).
 unfold half_excess. cbv zeta.
 destruct m as [|[|[|[|m]]]];[| | | |lia];
 (destruct a as [|[|a]];[destruct (FA eq_refl)|destruct (OA eq_refl) as [[]|[]]|]);
 (destruct b as [|[|b]];[destruct (FB eq_refl)|destruct (OB eq_refl) as [[]|[]]|]);
 subst; lia.
Qed.



(* The splice of Splice.v with marks allowed on the left, and with any
   return on the right, marked or not, that clears the right child. *)
Theorem splice2 h r L e F f B G g :
 0<h ->
 gplay (tpreds h) (S (S r)) [] L e [1] ->
 gplay (tpreds h) (S r) [] F f B -> In 1 B -> length B<=r ->
 gplay (tpreds h) (S r) B G g [] ->
 exists w, gplay (tpreds (S h)) (S (S r)) [] w (e+f+g+1) [1] /\
           length w=length L+length F+length G+2.
Proof.
 intros H P Q I J Gp.
 assert (A:at_level (S h) h 2) by (apply first;lia).
 assert (D:at_level (S h) h 3) by (apply first;lia).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ Q (empty_ok h)) as [N T].
 destruct (timed _ _ _ A [] ltac:(intros x F0;inversion F0)
   _ _ _ _ _ P (proj2 (empty_ok h)) [] (NoDup_nil _) (sameb_refl _))
   as (a&X&U&E&F1).
 change (sameb X [2]) in E.
 assert (X=[2]) by (eapply just;[eapply gplay_nodup;[exact U|constructor]|auto]).
 subst X. cbn [length Nat.add] in U.
 assert (N2:NoDup [2]) by (constructor;[simpl;tauto|constructor]).
 destruct (timed _ _ _ D [2] (clear_one h 3 2 ltac:(lia))
   _ _ _ _ _ Q (proj2 (empty_ok h)) [2] N2 (sameb_refl _))
   as (b&Y&V&W&G1).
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
 destruct (timed _ _ _ D [1] (clear_one h 3 1 ltac:(lia))
   _ _ _ _ _ Gp T Z NZ WZ) as (c&Y'&Rev&Done&L').
 cbn [length Nat.add] in Rev.
 assert (Y'=[1]) by (apply just;[eapply gplay_nodup;[exact Rev|exact NZ]|exact Done]).
 subst Y'.
 assert (End:gplay (tpreds (S h)) (S (S r)) Y (Place 1::Merge 2::c) (0+(1+g)) [1]).
 { eapply gplay_cons;[exact place|eapply gplay_cons;[exact lift|exact Rev]]. }
 exists (a++b++Place 1::Merge 2::c). split.
 - pose proof (gplay_join _ _ _ _ _ _ _ _ _ U (gplay_join _ _ _ _ _ _ _ _ _ V End)) as Jn.
   replace (e+f+g+1) with (e+(f+(0+(1+g)))) by lia. exact Jn.
 - rewrite !app_length. cbn [length]. lia.
Qed.

(* Embedding a play on a child tree at 2 or 3. *)
Lemma embed k v frame sp C ms w D X :
 2<=v<=3 -> clear_of k v frame ->
 gplay (tpreds k) sp C ms w D -> tidy k C ->
 NoDup X -> sameb X (board v frame C) ->
 exists ns Q, gplay (tpreds (S k)) (length frame+sp) X ns w Q /\
   sameb Q (board v frame D) /\ length ns=length ms /\ NoDup Q /\ tidy k D.
Proof.
 intros V F P T N E.
 destruct (timed _ _ _ (first k v V) frame F _ _ _ _ _ P (proj2 T) X N E) as (ns&Q&R&S0&L).
 exists ns,Q. split;[exact R|split;[exact S0|split;[exact L|split]]].
 - eapply gplay_nodup;eauto.
 - apply (TwoGuards.tidy_run _ _ _ _ _ _ P T).
Qed.

Lemma addr3 z : 1<=z -> 3<=addr 3 z.
Proof.
 intro Z. destruct (Nat.eq_dec z 1) as [->|N];[cbv;lia|].
 pose proof (strict 3 1 z ltac:(lia)). change (addr 3 1) with 3 in H. lia.
Qed.

Lemma none_empty C : sameb C [] -> C=[].
Proof. intro E. destruct C as [|x C];auto. destruct (E x) as [K _]. destruct (K (or_introl eq_refl)). Qed.

(* The right child, of height S k with k = S g, in s-1 places. Its two
   children are trees of q-1 nodes, q = 2^(S k) = 4p, p = 2^g. *)
Section Right.
Variable g:nat.
Hypothesis G1:1<=g.
Variable s:nat.
Hypothesis Lo:2^(S (S g))+1<=s.
Hypothesis Hi:s<=2*2^(S (S g)).

Lemma sizes : 2^(S (S g))=4*2^g /\ 2<=2^g /\ 2^(S (S (S g)))=8*2^g /\ 2^(S g)=2*2^g.
Proof.
 rewrite !Nat.pow_succ_r'. split;[lia|split;[|lia]].
 change 2 with (2^1) at 1. apply Nat.pow_le_mono_r;lia.
Qed.

(* Clean a grandchild with no marks in r places, r at least its size. *)
Lemma clean_small r : 2^(S (S g))<=r+1 -> 2^(S (S g))<=s -> r<=s ->
 exists L, gplay (tpreds (S g)) r [] L 0 [1] /\ length L=2*2^(S (S g))-3.
Proof.
 intros R _ _. destruct sizes as (E&P&E3&E1).
 destruct (targets_from (S g) r ltac:(lia) ltac:(lia) ltac:(lia))
   as [(L&PL&LL) _]. exists L. split;[exact PL|]. cbv zeta in LL. lia.
Qed.

Lemma pair_root : tpreds (S (S g)) 1 = [2;3].
Proof.
 destruct sizes as (E&P&E3&E1).
 destruct (tpreds_cases (S (S g)) 1 (tpreds_stored (S (S g)) 1 ltac:(lia)))
   as [_ [[_ K]|[Z _]]];[exact K|lia].
Qed.

Lemma lift_at v : 2<=v<=3 -> forall C, In v C -> ~In (2*v) C ->
 gmstep (tpreds (S (S g))) (s-1) C (Merge v) (del v C) 1.
Proof.
 intros V C I N. destruct sizes as (E&P&E3&E1).
 apply gmstep_merge;[exact I|]. exists (2*v).
 destruct (tpreds_cases (S (S g)) v (tpreds_stored (S (S g)) v ltac:(lia)))
   as [_ [[_ K]|[Z _]]];[|lia].
 rewrite K. split;[left;auto|].
 pose proof (tpreds_stored (S (S g)) (2*v) ltac:(lia)).
 unfold covered. tauto.
Qed.

(* One grandchild visited and returned, the other cleaned and lifted
   with one mark. *)
Theorem right_one : exists F B G,
 gplay (tpreds (S (S g))) (s-1) [] F 0 B /\ In 1 B /\ length B<=s-2 /\
 gplay (tpreds (S (S g))) (s-1) B G 1 [] /\
 length F+length G=4*2^(S (S g))-2+2*(2^(S (S g))+3-s).
Proof.
 destruct sizes as (E&P&E3&E1).
 destruct (clean_small (s-1) ltac:(lia) ltac:(lia) ltac:(lia)) as (L2&P2&H2).
 destruct (embed (S g) 2 [] (s-1) [] L2 0 [1] [] ltac:(lia) ltac:(intros x [])
   P2 (empty_ok _) (NoDup_nil _) (sameb_refl _)) as (a&X&U&EX&La&NX&_).
 change (sameb X [2]) in EX. assert (X=[2]) by (apply just;auto). subst X.
 cbn [length Nat.add] in U.
 set (T:=2^(S (S g))-(2^(S (S g))+3-s)).
 destruct (play_of _ _ _ _ (fill g G1 (s-2) T ltac:(unfold T;lia) ltac:(unfold T;lia) ltac:(lia)))
   as (Vm&D&PV&LV&ND&SD).
 assert (N2:NoDup [2]) by (constructor;[simpl;tauto|constructor]).
 destruct (embed (S g) 3 [2] (s-2) [] Vm 0 D [2] ltac:(lia) (clear_one _ 3 2 ltac:(lia))
   PV (empty_ok _) N2 (sameb_refl _)) as (b&Y&V&W&Lb&NY&TD).
 replace (length [2]+(s-2)) with (s-1) in V by (cbn;lia).
 assert (D1:In 1 D) by (apply SD,in_seq;unfold T;lia).
 assert (LD:length D<=T-1) by (rewrite <-(seq_length (T-1) 1);apply sameb_length;auto).
 assert (Y1:~In 1 Y).
 { intro K. apply W in K. unfold board in K. apply in_app_iff in K.
   destruct K as [K|[K|[]]];[|lia]. apply in_map_iff in K as (z&K&Z).
   destruct (tpreds_cases _ _ (proj2 TD z Z)) as [[Z1 _] _].
   pose proof (addr3 z Z1). lia. }
 assert (Y2:In 2 Y) by (apply W;unfold board;apply in_or_app;right;left;auto).
 assert (Y3:In 3 Y) by (apply W;unfold board;apply in_or_app;left;apply in_map_iff;exists 1;auto).
 assert (LY:length Y<=T).
 { pose proof (sameb_length Y _ NY W) as K. unfold board in K.
   rewrite app_length,map_length in K. cbn [length] in K. unfold T in *. lia. }
 assert (place:gmstep (tpreds (S (S g))) (s-1) Y (Place 1) (1::Y) 0).
 { constructor;[apply tpreds_stored;lia|exact Y1| |unfold T in LY;lia].
   rewrite pair_root. intros u [<-|[<-|[]]];right;auto. }
 assert (unplace:gmstep (tpreds (S (S g))) (s-1) (1::Y) (Unplace 1) (del 1 (1::Y)) 0).
 { constructor;[left;auto|]. rewrite pair_root. intros u [<-|[<-|[]]];right;right;auto. }
 destruct (gplay_back _ _ _ _ _ _ PV eq_refl (empty_ok _) ltac:(simpl;lia) D ND (sameb_refl _))
   as (back&C'&PB&LB&NC). apply none_empty in NC. subst C'.
 assert (NZ:NoDup (del 1 (1::Y))) by (apply NoDup_filter;constructor;auto).
 assert (WZ:sameb (del 1 (1::Y)) (board 3 [2] D)).
 { intro x. rewrite in_del. cbn [In]. rewrite <-(W x).
   split;[intros [[<-|K] N];[contradiction|exact K]|intro K;split;[right;exact K|intros ->;contradiction]]. }
 destruct (embed (S g) 3 [2] (s-2) D back 0 [] (del 1 (1::Y)) ltac:(lia) (clear_one _ 3 2 ltac:(lia))
   PB TD NZ WZ) as (c&Z&R&WR&Lc&NZ'&_).
 replace (length [2]+(s-2)) with (s-1) in R by (cbn;lia).
 change (sameb Z [2]) in WR. assert (Z=[2]) by (apply just;auto). subst Z.
 assert (lift:gmstep (tpreds (S (S g))) (s-1) [2] (Merge 2) [] 1).
 { apply (lift_at 2 ltac:(lia) [2] (or_introl eq_refl)). simpl. lia. }
 exists (a++b++[Place 1]),(1::Y),(Unplace 1::c++[Merge 2]).
 split;[|split;[left;auto|split;[cbn [length];unfold T in LY;lia|split]]].
 - pose proof (gplay_join _ _ _ _ _ _ _ _ _ U
     (gplay_join _ _ _ _ _ _ _ _ _ V (gplay_cons _ _ _ _ _ _ _ _ _ place (gplay_nil _ _ _)))) as J.
   exact J.
 - exact (gplay_cons _ _ _ _ _ _ _ _ _ unplace
     (gplay_join _ _ _ _ _ _ _ _ _ R (gplay_cons _ _ _ _ _ _ _ _ _ lift (gplay_nil _ _ _)))).
 - cbn [length]. rewrite !app_length. cbn [length]. rewrite Lb,Lc,LB,La,LV,H2. unfold T. lia.
Qed.

(* Both grandchildren cleaned, each lifted with one mark. *)
Theorem right_two : exists F B G,
 gplay (tpreds (S (S g))) (s-1) [] F 0 B /\ In 1 B /\ length B<=s-2 /\
 gplay (tpreds (S (S g))) (s-1) B G 2 [] /\
 length F+length G=4*2^(S (S g))-2.
Proof.
 destruct sizes as (E&P&E3&E1).
 destruct (clean_small (s-1) ltac:(lia) ltac:(lia) ltac:(lia)) as (L2&P2&H2).
 destruct (embed (S g) 2 [] (s-1) [] L2 0 [1] [] ltac:(lia) ltac:(intros x [])
   P2 (empty_ok _) (NoDup_nil _) (sameb_refl _)) as (a&X&U&EX&La&NX&_).
 change (sameb X [2]) in EX. assert (X=[2]) by (apply just;auto). subst X.
 cbn [length Nat.add] in U.
 destruct (clean_small (s-2) ltac:(lia) ltac:(lia) ltac:(lia)) as (L3&P3&H3).
 assert (N2:NoDup [2]) by (constructor;[simpl;tauto|constructor]).
 destruct (embed (S g) 3 [2] (s-2) [] L3 0 [1] [2] ltac:(lia) (clear_one _ 3 2 ltac:(lia))
   P3 (empty_ok _) N2 (sameb_refl _)) as (b&Y&V&W&Lb&NY&_).
 replace (length [2]+(s-2)) with (s-1) in V by (cbn;lia).
 change (sameb Y [3;2]) in W.
 assert (Y1:~In 1 Y) by (intro K;apply W in K;simpl in K;lia).
 assert (LY:length Y<=2) by (apply (sameb_length Y [3;2]);auto).
 assert (place:gmstep (tpreds (S (S g))) (s-1) Y (Place 1) (1::Y) 0).
 { constructor;[apply tpreds_stored;lia|exact Y1| |lia].
   rewrite pair_root. intros u [<-|[<-|[]]];right;apply W;simpl;auto. }
 assert (unplace:gmstep (tpreds (S (S g))) (s-1) (1::Y) (Unplace 1) (del 1 (1::Y)) 0).
 { constructor;[left;auto|]. rewrite pair_root. intros u [<-|[<-|[]]];right;right;apply W;simpl;auto. }
 set (Y0:=del 1 (1::Y)).
 assert (S0:sameb Y0 [3;2]).
 { intro x. unfold Y0. rewrite in_del. cbn [In]. rewrite (W x). simpl. lia. }
 assert (lift2:gmstep (tpreds (S (S g))) (s-1) Y0 (Merge 2) (del 2 Y0) 1).
 { apply lift_at;[lia|apply S0;simpl;auto|intro K;apply S0 in K;simpl in K;lia]. }
 assert (S1:sameb (del 2 Y0) [3]).
 { intro x. rewrite in_del,(S0 x). simpl. lia. }
 assert (lift3:gmstep (tpreds (S (S g))) (s-1) (del 2 Y0) (Merge 3) (del 3 (del 2 Y0)) 1).
 { apply lift_at;[lia|apply S1;simpl;auto|intro K;apply S1 in K;simpl in K;lia]. }
 assert (S2:del 3 (del 2 Y0)=[]).
 { apply none_empty. intro x. rewrite in_del,(S1 x). simpl. lia. }
 rewrite S2 in lift3.
 exists (a++b++[Place 1]),(1::Y),[Unplace 1;Merge 2;Merge 3].
 split;[|split;[left;auto|split;[cbn [length];lia|split]]].
 - exact (gplay_join _ _ _ _ _ _ _ _ _ U
     (gplay_join _ _ _ _ _ _ _ _ _ V (gplay_cons _ _ _ _ _ _ _ _ _ place (gplay_nil _ _ _)))).
 - exact (gplay_cons _ _ _ _ _ _ _ _ _ unplace
     (gplay_cons _ _ _ _ _ _ _ _ _ lift2 (gplay_cons _ _ _ _ _ _ _ _ _ lift3 (gplay_nil _ _ _)))).
 - rewrite !app_length. cbn [length]. rewrite Lb,La,H2,H3. lia.
Qed.
End Right.

Section Final.
Variable g:nat.
Hypothesis G1:1<=g.
Variable s:nat.
Hypothesis Lo:2^(S (S g))+1<=s.
Hypothesis Hi:s<=2*2^(S (S g)).
Local Notation tree := (tpreds (S (S (S g)))).
Local Notation q := (2^(S (S g))).
Local Notation floor := (2*(2^(S (S (S (S g))))-1)-1).

Lemma big_sizes : 2^(S (S (S g)))=2*q /\ 2^(S (S (S (S g))))=4*q /\ 8<=q /\ 2*2^(S g)=q.
Proof.
 assert (2<=2^g) by (change 2 with (2^1) at 1;apply Nat.pow_le_mono_r;lia).
 rewrite !Nat.pow_succ_r'. lia.
Qed.

(* The fewest moves with at most m marks is never below the floor
   plus twice the excess. *)
Theorem half_lower m w k : gplay tree s [] w k [1] -> k<=m ->
 floor+2*half_excess (S g) s m<=length w.
Proof.
 intros P K. destruct big_sizes as (B3&B4&Q8&B1).
 apply (tree_gap s (S (S (S g))) k w P).
 intros a kk x M A. exact (half_bound (S g) s m ltac:(lia) ltac:(lia) ltac:(lia) a kk x M ltac:(lia)).
Qed.

Lemma room s' : s'=s -> s=S (S (s-2)) /\ s-1=S (s-2).
Proof. intros _. destruct big_sizes as (_&_&Q8&_). lia. Qed.

Lemma glue L e F f B G h0 :
 gplay (tpreds (S (S g))) s [] L e [1] ->
 gplay (tpreds (S (S g))) (s-1) [] F f B -> In 1 B -> length B<=s-2 ->
 gplay (tpreds (S (S g))) (s-1) B G h0 [] ->
 exists w, gplay tree s [] w (e+f+h0+1) [1] /\ length w=length L+length F+length G+2.
Proof.
 intros PL PF I J PG. destruct (room s eq_refl) as [E1 E2].
 rewrite E1 in PL. rewrite E2 in PF,PG.
 destruct (splice2 (S (S g)) (s-2) L e F f B G h0 ltac:(lia) PL PF I J PG) as (w&W&LW).
 rewrite <-E1 in W. exists w;auto.
Qed.

Lemma left_unmarked : exists L, gplay (tpreds (S (S g))) s [] L 0 [1] /\
 length L=2*(2*q-1)-1+2*(2*q-1-s).
Proof.
 destruct big_sizes as (B3&B4&Q8&B1).
 destruct (targets_from (S (S g)) s ltac:(lia) ltac:(lia) ltac:(lia)) as [(L&PL&LL) _].
 exists L. split;[exact PL|]. cbv zeta in LL. rewrite LL,B3. lia.
Qed.

Lemma left_marked : exists L e, gplay (tpreds (S (S g))) s [] L e [1] /\ e<=1 /\
 length L=2*(2*q-1)-1.
Proof.
 destruct big_sizes as (B3&B4&Q8&B1).
 destruct (one_mark_time (S g) s ltac:(lia) ltac:(lia) ltac:(lia)) as [(L&e&PL&E&LL) _].
 exists L,e. split;[exact PL|split;[exact E|]]. rewrite LL.
 unfold price,one_gap. cbv zeta. lia.
Qed.

Theorem half_upper m : 1<=m -> exists w k, gplay tree s [] w k [1] /\ k<=m /\
 length w=floor+2*half_excess (S g) s m.
Proof.
 intro M. destruct big_sizes as (B3&B4&Q8&B1).
 unfold half_excess. cbv zeta.
 destruct m as [|[|[|[|m]]]];[lia| | | |].
 - destruct (one_mark_time (S (S g)) s ltac:(lia) ltac:(lia) ltac:(lia)) as [(w&k&P&K&LW) _].
   exists w,k. split;[exact P|split;[exact K|]]. rewrite LW,B4. unfold price,one_gap. cbv zeta.
   rewrite B3. lia.
 - destruct left_unmarked as (L&PL&LL).
   destruct (right_one g G1 s Lo Hi) as (F&B&G&PF&I&J&PG&LFG).
   destruct (glue _ _ _ _ _ _ _ PL PF I J PG) as (w&W&LW).
   exists w,2. split;[exact W|split;[lia|]]. rewrite LW,B4. lia.
 - destruct left_marked as (L&e&PL&E&LL).
   destruct (right_one g G1 s Lo Hi) as (F&B&G&PF&I&J&PG&LFG).
   destruct (glue _ _ _ _ _ _ _ PL PF I J PG) as (w&W&LW).
   exists w,(e+0+1+1). split;[exact W|split;[lia|]]. rewrite LW,B4. lia.
 - destruct left_marked as (L&e&PL&E&LL).
   destruct (right_two g G1 s Lo Hi) as (F&B&G&PF&I&J&PG&LFG).
   destruct (glue _ _ _ _ _ _ _ PL PF I J PG) as (w&W&LW).
   exists w,(e+0+2+1). split;[exact W|split;[lia|]]. rewrite LW,B4. lia.
Qed.

(* With at least one mark the fewest moves are exact. *)
Theorem half_exact m t : 1<=m -> least (S (S g)) s m t ->
 t=floor+2*half_excess (S g) s m.
Proof.
 intros M [(w&k&P&K&<-) Low].
 destruct (half_upper m M) as (v&j&Q&J&LV).
 pose proof (half_lower m w k P K). specialize (Low v j Q J). lia.
Qed.

(* Each further mark saves no more than the one before it. *)
Theorem half_savings_shrink m t0 t1 t2 :
 least (S (S g)) s m t0 -> least (S (S g)) s (S m) t1 -> least (S (S g)) s (S (S m)) t2 ->
 t1-t2<=t0-t1.
Proof.
 intros A B C. destruct big_sizes as (B3&B4&Q8&B1).
 rewrite (half_exact (S m) t1 ltac:(lia) B), (half_exact (S (S m)) t2 ltac:(lia) C).
 assert (L0:floor+2*half_excess (S g) s m<=t0)
   by (destruct A as [(w&k&P&K&<-) _];exact (half_lower m w k P K)).
 unfold half_excess in *. cbv zeta in *.
 destruct m as [|[|[|[|m]]]];lia.
Qed.
End Final.

(* Height three: the plays are found by search and checked move by move. *)
Definition play_5_1 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 5; 8; 10; 9; 4; 8; 9; 11; 12; 13; 6; 12; 13; 14; 15; 7; 14; 3; 15; 1; 2; 3; 12; 13; 6; 12; 13; 14; 15; 7; 14; 15].
Definition play_5_2 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 14; 3; 15; 1; 2; 3; 12; 13; 6; 12; 13; 14; 15; 7; 14; 15].
Definition play_5_3 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 14; 3; 15; 1; 2; 3; 6; 14; 15; 7; 14; 15].
Definition play_5_4 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 14; 3; 15; 1; 2; 3; 6; 7].
Definition play_6_1 := [8; 9; 4; 8; 10; 11; 5; 2; 5; 8; 4; 8; 9; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 7; 1; 2; 7; 3; 7; 12; 13; 6; 12; 13; 14; 15].
Definition play_6_2 := [8; 9; 4; 8; 10; 11; 5; 2; 5; 8; 4; 8; 9; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 7; 1; 2; 7; 3; 6; 7; 14; 15].
Definition play_6_3 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 7; 1; 2; 7; 3; 6; 7; 14; 15].
Definition play_6_4 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 6; 1; 2; 3; 7; 14; 15].
Definition play_7_1 := [8; 9; 4; 10; 11; 5; 2; 4; 5; 8; 9; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 7; 12; 13; 6; 12; 13; 14; 15].
Definition play_7_2 := [8; 9; 4; 10; 11; 5; 2; 4; 5; 8; 9; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 6; 7; 14; 15].
Definition play_7_3 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 6; 7; 14; 15].
Definition play_7_4 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 6; 7; 14; 15].
Definition play_8_1 := [8; 9; 4; 10; 11; 5; 2; 4; 5; 8; 9; 10; 11; 12; 13; 6; 12; 14; 15; 7; 3; 1; 2; 3; 7; 12; 6; 12; 13; 14; 15].
Definition play_8_2 := [8; 9; 4; 8; 9; 12; 13; 6; 14; 15; 7; 3; 6; 7; 10; 11; 12; 5; 13; 2; 14; 1; 2; 3; 4; 5; 10; 11; 15].
Definition play_8_3 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 6; 7; 14; 15].
Definition play_8_4 := [8; 9; 4; 8; 9; 10; 11; 5; 2; 4; 5; 10; 11; 12; 13; 6; 12; 13; 14; 15; 7; 3; 1; 2; 3; 6; 7; 14; 15].

Lemma at_5_1 : exists w, gplay (tpreds 3) 5 [] w 1 [1] /\ length w=41.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 5 [] play_5_1=Some (1,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_5_2 : exists w, gplay (tpreds 3) 5 [] w 2 [1] /\ length w=37.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 5 [] play_5_2=Some (2,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_5_3 : exists w, gplay (tpreds 3) 5 [] w 3 [1] /\ length w=33.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 5 [] play_5_3=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_5_4 : exists w, gplay (tpreds 3) 5 [] w 4 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 5 [] play_5_4=Some (4,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_6_1 : exists w, gplay (tpreds 3) 6 [] w 1 [1] /\ length w=37.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 6 [] play_6_1=Some (1,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_6_2 : exists w, gplay (tpreds 3) 6 [] w 2 [1] /\ length w=33.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 6 [] play_6_2=Some (2,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_6_3 : exists w, gplay (tpreds 3) 6 [] w 3 [1] /\ length w=31.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 6 [] play_6_3=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_6_4 : exists w, gplay (tpreds 3) 6 [] w 4 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 6 [] play_6_4=Some (4,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_7_1 : exists w, gplay (tpreds 3) 7 [] w 1 [1] /\ length w=33.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 7 [] play_7_1=Some (1,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_7_2 : exists w, gplay (tpreds 3) 7 [] w 2 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 7 [] play_7_2=Some (2,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_7_3 : exists w, gplay (tpreds 3) 7 [] w 3 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 7 [] play_7_3=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_7_4 : exists w, gplay (tpreds 3) 7 [] w 3 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 7 [] play_7_4=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_8_1 : exists w, gplay (tpreds 3) 8 [] w 1 [1] /\ length w=31.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 8 [] play_8_1=Some (1,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_8_2 : exists w, gplay (tpreds 3) 8 [] w 2 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 8 [] play_8_2=Some (2,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_8_3 : exists w, gplay (tpreds 3) 8 [] w 3 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 8 [] play_8_3=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.
Lemma at_8_4 : exists w, gplay (tpreds 3) 8 [] w 3 [1] /\ length w=29.
Proof.
 assert (E:CountedPlays.replay (tpreds 3) 8 [] play_8_4=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&L). exists w. split;[exact P|rewrite L;reflexivity].
Qed.

Theorem height3_upper s m : 5<=s<=8 -> 1<=m -> exists w k, gplay (tpreds 3) s [] w k [1] /\ k<=m /\
 length w=2*(2^4-1)-1+2*half_excess 1 s m.
Proof.
 intros R M. assert (E:s=5\/s=6\/s=7\/s=8) by lia.
 assert (F:m=1\/m=2\/m=3\/4<=m) by lia.
 assert (Z:forall s m, 4<=m -> half_excess 1 s m=0)
   by (intros s0 m0 K;destruct m0 as [|[|[|[|m0]]]];[lia|lia|lia|lia|reflexivity]).
 destruct E as [-> | [-> | [-> | ->]]];destruct F as [-> | [-> | [-> | F]]];try (rewrite (Z _ _ F)).
 - destruct at_5_1 as (w&P&L). exists w,1. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_5_2 as (w&P&L). exists w,2. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_5_3 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_5_4 as (w&P&L). exists w,4. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_6_1 as (w&P&L). exists w,1. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_6_2 as (w&P&L). exists w,2. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_6_3 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_6_4 as (w&P&L). exists w,4. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_7_1 as (w&P&L). exists w,1. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_7_2 as (w&P&L). exists w,2. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_7_3 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_7_4 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_8_1 as (w&P&L). exists w,1. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_8_2 as (w&P&L). exists w,2. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_8_3 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
 - destruct at_8_4 as (w&P&L). exists w,3. split;[exact P|split;[lia|rewrite L;reflexivity]].
Qed.

Theorem height3_exact s m t : 5<=s<=8 -> 1<=m -> least 2 s m t ->
 t=2*(2^4-1)-1+2*half_excess 1 s m.
Proof.
 intros R M [(w&k&P&K&<-) Low].
 destruct (height3_upper s m R M) as (v&j&Q&J&LV).
 pose proof (tree_gap s 3 k w P (half_excess 1 s m)
   (fun a kk x Mn A => half_bound 1 s m ltac:(lia) ltac:(simpl;lia) ltac:(simpl;lia) a kk x Mn ltac:(lia))).
 specialize (Low v j Q J). lia.
Qed.

Theorem height3_savings_shrink s m t0 t1 t2 : 5<=s<=8 ->
 least 2 s m t0 -> least 2 s (S m) t1 -> least 2 s (S (S m)) t2 -> t1-t2<=t0-t1.
Proof.
 intros R A B C.
 rewrite (height3_exact s (S m) t1 R ltac:(lia) B),(height3_exact s (S (S m)) t2 R ltac:(lia) C).
 assert (L0:2*(2^4-1)-1+2*half_excess 1 s m<=t0).
 { destruct A as [(w&k&P&K&<-) _].
   exact (tree_gap s 3 k w P _ (fun a kk x Mn A => half_bound 1 s m ltac:(lia) ltac:(simpl;lia)
     ltac:(simpl;lia) a kk x Mn ltac:(lia))). }
 unfold half_excess in *. cbv zeta in *. simpl Nat.pow in *.
 destruct m as [|[|[|[|m]]]];lia.
Qed.

Print Assumptions half_exact.
Print Assumptions half_savings_shrink.
Print Assumptions height3_exact.
Print Assumptions height3_savings_shrink.
