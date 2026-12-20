(* BigRoom.v: the unmarked targets in a room that holds every site.

   Splice.targets asks two things of the tree one height down, with
   n = 2^(S h) - 1 sites: a clean unmarked play of 2n - 1 + 2(n - s)
   moves with s pennies, and an unmarked play with s - 1 pennies that
   ends on a board of at most s - 2 sites holding the root, in
   2n - min(n, s - 2) moves. When s >= n + 2 both are direct: place every
   site from the last index down to 1 (n moves), then for the clean play
   lift sites 2, 3, ..., n in order (n - 1 moves). So the premise
   [targets] holds at every height once s >= 2^(S h) + 1, and the one-mark
   time and the vanishing of every later saving in Diminish.v hold there
   without it. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice Diminish.
Import ListNotations.

Section Fill.
Variable h : nat.
Local Notation n := (2^(S h)-1).
Local Notation pr := (tpreds h).

Fixpoint downs (j:nat) : list move :=
 match j with 0 => [] | S k => Place (S k) :: downs k end.
Fixpoint lifts (j k:nat) : list move :=
 match k with 0 => [] | S k' => Unplace j :: lifts (S j) k' end.

Lemma pr_site v : 1<=v<=n -> pr v <> [] /\
 (forall u, In u (pr v) -> u=0 \/ v<u<=n).
Proof.
 intros [V1 V2]. assert (P:1<=2^h) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero;lia).
 assert (Q:2^(S h)=2*2^h) by (rewrite Nat.pow_succ_r';lia).
 unfold tpreds. destruct (v=?0) eqn:E0;[apply Nat.eqb_eq in E0;lia|].
 destruct (2^(S h)<=?v) eqn:E1;[apply Nat.leb_le in E1;lia|]. cbn [orb].
 destruct (v<?2^h) eqn:E.
 - apply Nat.ltb_lt in E. split;[discriminate|].
   intros u [<-|[<-|[]]];right;lia.
 - split;[discriminate|]. intros u [<-|[]];left;reflexivity.
Qed.

Lemma covers C u v : 1<=v<=n -> In u (pr v) ->
 (forall x, v<x<=n -> In x C) -> covered pr C u.
Proof.
 intros V U A. destruct (proj2 (pr_site v V) u U) as [->|W].
 - left. unfold tpreds. reflexivity.
 - right. apply A. exact W.
Qed.

Lemma fill sp j : j<=n -> n<=sp ->
 gplay pr sp (seq (S j) (n-j)) (downs j) 0 (seq 1 n).
Proof.
 induction j as [|j IH];intros J R.
 - cbn [downs]. rewrite Nat.sub_0_r. constructor.
 - cbn [downs]. refine (gplay_cons _ _ _ _ _ 0 _ 0 _ _ _).
   + apply gmstep_place.
     * exact (proj1 (pr_site (S j) ltac:(lia))).
     * rewrite in_seq. lia.
     * intros u U. apply (covers _ u (S j));[lia|exact U|].
       intros x X. rewrite in_seq. lia.
     * rewrite seq_length. lia.
   + replace (S j :: seq (S (S j)) (n - S j)) with (seq (S j) (n-j)).
     * apply IH;lia.
     * replace (n-j) with (S (n - S j)) by lia. reflexivity.
Qed.

Lemma del_head x l : ~In x l -> del x l = l.
Proof.
 intro N. unfold del. induction l as [|y l IH];[reflexivity|].
 simpl. destruct (y=?x) eqn:E.
 - apply Nat.eqb_eq in E. subst. simpl in N. tauto.
 - simpl. f_equal. apply IH. simpl in N. tauto.
Qed.

Lemma clear sp j : 2<=j -> j+0<=S n ->
 gplay pr sp (1::seq j (S n-j)) (lifts j (S n-j)) 0 [1].
Proof.
 intros J. remember (S n-j) as k eqn:K. revert j J K.
 induction k as [|k IH];intros j J K L.
 - cbn [lifts]. constructor.
 - cbn [lifts]. refine (gplay_cons _ _ _ _ _ 0 _ 0 _ _ _).
   + apply gmstep_unplace.
     * right. apply in_seq. lia.
     * intros u U. apply (covers _ u j);[lia|exact U|].
       intros x X. right. rewrite in_seq. lia.
   + replace (del j (1::seq j (S k))) with (1::seq (S j) k).
     * apply IH;lia.
     * cbn [seq]. unfold del. cbn [filter]. rewrite (proj2 (Nat.eqb_neq 1 j)) by lia.
       rewrite Nat.eqb_refl. cbn [negb]. f_equal. symmetry. apply del_head.
       rewrite in_seq. lia.
Qed.

Lemma downs_length j : length (downs j) = j.
Proof. induction j;simpl;auto. Qed.
Lemma lifts_length j k : length (lifts j k) = k.
Proof. revert j;induction k;intro j;simpl;auto. Qed.

Theorem targets_big s : 2^(S h)+1<=s -> targets h s.
Proof.
 intro S0. assert (P:1<=n) by (assert (2<=2^(S h)) by (rewrite Nat.pow_succ_r';
   assert (1<=2^h) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero;lia);lia);lia).
 pose proof (fill s n ltac:(lia) ltac:(lia)) as F.
 pose proof (fill (s-1) n ltac:(lia) ltac:(lia)) as G.
 replace (n-n) with 0 in F,G by lia. cbn [seq] in F,G. split.
 - exists (downs n ++ lifts 2 (n-1)). split.
   + assert (E:seq 1 n = 1::seq 2 (S n-2)).
     { replace (S n - 2) with (n-1) by lia. replace n with (S (n-1)) at 1 by lia. reflexivity. }
     rewrite E in F. exact (join _ _ _ _ _ _ _ _ _ F (clear s 2 ltac:(lia) ltac:(lia))).
   + rewrite app_length,downs_length,lifts_length. lia.
 - exists (downs n),(seq 1 n). split;[exact G|]. split;[rewrite in_seq;lia|].
   rewrite seq_length,downs_length. split;lia.
Qed.
End Fill.

Section Big.
Variable h : nat.
Local Notation a := (2^(S h)).

Theorem one_mark_time_big s : 0<h -> a+1<=s -> optimal (S h) s.
Proof.
 intros H S0. apply exact_time;[exact H| |exact (targets_big h s S0)].
 assert (1<a) by (apply Nat.pow_gt_1;lia). lia.
Qed.

Theorem marks_after_the_first_big s m t : 0<h -> a+1<=s ->
 1<=m -> least h s m t -> t=2*(2*a-1)-1.
Proof. intros H S0. exact (every_mark_after_the_first h s m t H S0 (targets_big h s S0)). Qed.

Theorem savings_vanish_big s m t0 t1 t2 : 0<h -> a+1<=s ->
 least h s m t0 -> least h s (S m) t1 -> least h s (S (S m)) t2 -> t1-t2 <= t0-t1.
Proof. intros H S0. exact (later_savings_vanish h s m t0 t1 t2 H S0 (targets_big h s S0)). Qed.
End Big.
Print Assumptions targets_big.
Print Assumptions one_mark_time_big.
Print Assumptions marks_after_the_first_big.
Print Assumptions savings_vanish_big.
