(** Undo the high checkpoint after the side that supported it was wiped. *)
From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll TreeHome.
Import ListNotations LastPenny.
Local Arguments Nat.mul : simpl never.

(** Build any selection of the usual stack. Omit the erased side. *)
Lemma omit h m c C room x :
 4+m<=133 -> at_level h (4+m) c -> tidy h C -> clear_of (4+m) c C ->
 length C+(4+m+3)<=room ->
 exists t, treach h room (del x C) (del x (spineB m c C)) t.
Proof.
 revert c C room. induction m; intros c C room range L good apart space;
 assert (T:tidy h (del x C)) by
   (split;[apply NoDup_filter,good|intros y I;apply in_del in I;apply good;tauto]);
 pose proof (del_length_le x C) as short.
 - change (spineB 0 c C) with (c::C).
   unfold del at 2;cbn [filter]. destruct (c=?x).
   + exists 0;apply treach_refl.
   + eexists. apply (small_levels h 4 ltac:(lia) c L);auto.
     * intros y I;apply apart;apply in_del in I;tauto.
     * unfold del in *;lia.
 - replace (4+S m) with (S (4+m)) in L,apart by lia.
   destruct (frame_step h (4+m) c C L good apart) as (A&B&inner&fresh&clr&tid&off).
   destruct (IHm _ _ room ltac:(lia) B tid off ltac:(simpl;lia)) as (t&P).
   unfold del at 1 in P;cbn [filter] in P. destruct (2*c=?x).
   + exists t;exact P.
   + assert (U:clear_of (4+m) (2*c) (del x C)).
     { intros y I;apply clr;apply in_del in I;tauto. }
     destruct (Nat.eq_dec (4+m) 4) as [E|other].
     * eexists. eapply treach_trans;[|exact P].
       apply (small_levels h (4+m) ltac:(lia) _ A);auto;unfold del in *;lia.
     * eexists. eapply treach_trans;[|exact P].
       apply (tall_levels h 128 ltac:(lia) (4+m) ltac:(lia) _ A);auto;unfold del in *;lia.
Qed.

(** The exchange in ReleasedCheckpoint, stopped before the last climb. *)
Lemma checkpoint h m c B room :
 31<m<=62 -> chain_ok h m c B -> tidy h B ->
 length B+5<=room ->
 let z:=rspine (m-31) c in let D:=z::del (2*z) B in
 play h room B D 1 /\ tidy h D /\ length D=length B /\ chain_ok h (m-31) c D.
Proof.
 intros bound K good space. set (a:=m-31). set (z:=rspine a c).
 assert (full:chain_ok h (a+31) c B) by (replace (a+31) with m by (unfold a;lia);auto).
 pose proof(chain_ok_lower h 31 a c B full) as base;fold z in base.
 pose proof(chain_ok_upper h 31 a c B full) as upper;fold z in upper.
 change (~In z B /\ In (2*z) B /\ 1<=z<2^h /\ chain_ok h 30 (2*z+1) B) in base.
 destruct base as (freeZ&left&interior&low).
 set (B':=z::del (2*z) B).
 assert (tid:tidy h B').
 { apply tidy_cons;[split;[apply NoDup_filter,good|intros x I;apply in_del in I;apply good;tauto]|
   intro I;apply in_del in I;tauto|apply stored_inner;auto]. }
 assert (sizes:length B'=length B) by (unfold B';cbn [length];apply del_length_nodup;[apply good|auto]).
 assert (low':chain_ok h 30 (2*z+1) B') by (unfold B';apply chain_ok_under;[lia|apply ReleasedCheckpoint.remove_under;[lia|auto]]).
 destruct(climb_free h 5 30 (2*z+1) B room ltac:(change(30<32);lia) low good space) as [n forward].
 destruct(climb_free h 5 30 (2*z+1) B' room ltac:(change(30<32);lia) low' tid ltac:(lia)) as [p reverse].
 apply treach_back in reverse;[|exact tid|lia].
 set (xs:=stops 5 30 (2*z+1)) in *.
 assert (large:forall x,In x xs -> 2*z<x) by (intros x I;pose proof(stops_ge 5 30 (2*z+1) x I);lia).
 assert (start:In (2*z+1) xs) by (apply stops_root;change (0<30<32);lia).
 assert (size:length xs<5) by (unfold xs;destruct(stops_size 5 30 (2*z+1)) as [_ S];destruct(S ltac:(change (31<32);lia));lia).
 assert (put:treach h room (xs++B) (z::(xs++B)) 1).
 { apply treach_place;[apply stored_inner;auto|rewrite in_app_iff;intro I;destruct I as [I|I];[specialize(large _ I);lia|contradiction]| |rewrite app_length;lia].
   intros u U;destruct(stored_inner h z interior) as [_ eq];rewrite eq in U;right;apply in_app_iff;destruct U as [<-|[<-|[]]];auto. }
 assert (after:sameb (del (2*z) (z::(xs++B))) (xs++B')).
 { intro x;unfold B';rewrite in_del;cbn [In];rewrite !in_app_iff;cbn [In];rewrite in_del.
   assert(In x xs -> x<>2*z) by (intro I;specialize(large _ I);lia). intuition lia. }
 pose proof(discard h room (z::(xs++B)) (2*z) ltac:(right;apply in_app_iff;auto)) as drop.
 pose proof(target _ _ _ _ _ _ after drop) as swapped.
 assert (top:chain_ok h a c B').
 { assert (D:B'=del (2*z) (z::B)) by (unfold B',del;cbn [filter];rewrite (proj2(Nat.eqb_neq z (2*z)) ltac:(lia));reflexivity).
   rewrite D;apply ReleasedFoot.above_removed;[fold z;lia|auto]. }
 split;[|split;[exact tid|split;auto]].
 change 1 with (0+0+1+0).
 eapply join;[|eapply free;exact reverse]. eapply join;[|exact swapped].
 eapply join;eapply free;eassumption.
Qed.

Lemma last_stack h m v : h=4+S m -> h<=66 -> 2<v ->
 play h (h+2) (del v (spineB (S m) 1 [])) [] 1.
Proof.
 intros E H long.
 assert (L:at_level h (S (4+m)) 1) by (replace (S (4+m)) with h by lia;apply root_level).
 destruct (frame_step h (4+m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (_&A&_).
 change (at_level h (4+m) 3) in A.
 destruct (omit h m 3 [] (h+2) v ltac:(lia) A (empty_tidy h) ltac:(intros x []) ltac:(simpl;lia)) as (t&R).
 change (play h (h+2) (del v (spineB m 3 [2])) [] 1).
 rewrite (spine_append m 3 [2]).
 assert (start:In 2 (del v (spineB m 3 []++[2]))).
 { rewrite in_del,in_app_iff;cbn [In];intuition lia. }
 assert (step:sameb (del 2 (del v (spineB m 3 []++[2]))) (del v (spineB m 3 []))).
 { intro x;rewrite !in_del,in_app_iff;cbn [In].
   assert (In x (spineB m 3 []) -> x<>2).
   { intro I;destruct (spineB_new m 3 [] x I) as [[]|G];lia. }
   intuition congruence. }
 change 1 with (1+0). eapply join;[exact (target _ _ _ _ _ _ step (discard _ _ _ _ start))|].
 eapply free;apply (treach_back h _ _ _ t R (empty_tidy h));simpl;lia.
Qed.

Theorem two_home h : 44<=h<=66 -> tour h (h-4) 2.
Proof.
 intro H. set (m:=h-5). assert (E:h=4+S m) by (unfold m;lia).
 assert (L:at_level h (4+S m) 1) by (rewrite <-E;apply root_level).
 destruct (spine_board h 4 (S m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (T&N&C).
 cbn [length] in N.
 destruct (checkpoint h (S m) 1 _ (h+2) ltac:(lia) C T ltac:(lia)) as (P&G&size&K).
 eapply (free_leg h _ 5 (S m-31) _ 2 ltac:(change (0<S m-31<32);lia) K G).
 - lia.
 - replace (h-4) with ((1+(S m-2))+1) by lia.
   eapply join;[|exact P].
   apply (spine_marked h (S m) 1 [] (h+2) ltac:(lia) L (empty_tidy h) ltac:(intros x []));simpl;lia.
 - eapply (join h _ _ _ _ 1 1);[exact (remove_foot _ _ _ _ G)|].
   apply (last_stack h m _ E ltac:(lia)). pose proof (rspine_lt (S m-31) 1 ltac:(lia));lia.
Qed.
Print Assumptions two_home.
