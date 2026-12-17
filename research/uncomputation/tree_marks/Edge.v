(* At s = 2^(h-1), a half closed at its root by at most two
   marks must still repeat at least one site. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Zones CutPrice.
Require Three Greedy.
Import ListNotations.
Module Edge.

Lemma positive s h a i x : menu s h a i x -> 1<=i.
Proof. intro K;inversion K;lia. Qed.

Lemma pair d a k x : 4<=2^S d ->
 menu (2^S d) (S d) a k x -> a<=2 -> 3<=k \/ 1<=x.
Proof.
 intros B R H. inversion R as [|? l r i j u v L T|? l r i j u v L T];subst.
 - left. pose proof (positive _ _ _ _ _ L). pose proof (positive _ _ _ _ _ T);lia.
 - right. pose proof (positive _ _ _ _ _ L). pose proof (positive _ _ _ _ _ T).
   destruct (Nat.eq_dec l 0).
   + pose proof (Three.Three.whole _ _ _ _ _ L ltac:(lia));lia.
   + pose proof (Three.Three.whole _ _ _ _ _ T ltac:(lia));lia.
Qed.

Lemma save d a c i j x y : 4<=2^S d ->
 menu (2^S d) (S d) a i x -> menu (2^S d) (S d) c j y ->
 a<=1 -> a+c<=3 ->
 (a+c<=2 -> 2^S d+2<=x+y+(1+i+j-2^S d)) /\
 4<=x+y+(1+i+j-2^S d).
Proof.
 intros B L R A C.
 pose proof (positive _ _ _ _ _ L). pose proof (positive _ _ _ _ _ R).
 destruct (Nat.eq_dec a 0).
 - pose proof (Three.Three.whole _ _ _ _ _ L ltac:(lia)).
   destruct (Nat.eq_dec c 3);[repeat rewrite Nat.pow_succ_r in * by lia;lia|].
   destruct (pair _ _ _ _ B R ltac:(lia)); repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - destruct (Nat.eq_dec c 2).
   + destruct (pair _ _ _ _ B R ltac:(lia)), (Three.Three.shell _ _ _ _ _ L A);
       repeat rewrite Nat.pow_succ_r in * by lia;lia.
   + destruct (Three.Three.shell _ _ _ _ _ L A),(Three.Three.shell _ _ _ _ _ R ltac:(lia));
       repeat rewrite Nat.pow_succ_r in * by lia;lia.
Qed.

Lemma both d e : 4<=2^S d -> e<=3 ->
 bound (2^S d) (S (S d)) e (if e<=?2 then 2^S d+2 else 4).
Proof.
 intros B C;apply combine;[lia|]. intros a c i j x y L R H.
 destruct (le_gt_dec a 1).
 - pose proof (save _ _ _ _ _ _ _ B L R ltac:(lia) ltac:(lia)).
   destruct (e<=?2) eqn:D;[apply Nat.leb_le in D|];lia.
 - pose proof (save _ _ _ _ _ _ _ B R L ltac:(lia) ltac:(lia)).
   destruct (e<=?2) eqn:D;[apply Nat.leb_le in D|];lia.
Qed.
Import Greedy.Greedy.

Lemma one_fee j s : 0<j -> 1<=fee j s.
Proof. destruct j;intro H;[lia|rewrite paid;lia]. Qed.

Lemma one_offer j s r : 1<j -> r<2^j -> 1<=offer j s r.
Proof.
 destruct j as [|j];[lia|]. intros H R.
 destruct (le_gt_dec r 1).
 - change (1<=offer (S j) s r). cbn [offer]. rewrite (proj2 (Nat.leb_le r 1) l);lia.
 - rewrite quote by lia. rewrite paid, (out j s r) by lia.
   pose proof (one_fee j s ltac:(lia));lia.
Qed.

Lemma double j s r :
 1<j -> r<=2^j -> 2<=cost (S j) s r.
Proof.
 intros H K. assert (2^j<>0) by (apply Nat.pow_nonzero;lia). rewrite out by (rewrite Nat.pow_succ_r by lia;lia).
 pose proof (one_fee j s ltac:(lia)).
 pose proof (one_offer j (s-1) (r-1) H ltac:(assert (2^j<>0) by (apply Nat.pow_nonzero;lia);lia));lia.
Qed.

Theorem four j s m : 1<j -> s=2^S j -> layout (S (S j)) s 0 (2^(S (S j))) m -> 5<=m.
Proof.
 intros H S0 L. pose proof (Greedy.Greedy.bound _ _ _ L) as B.
 pose proof (halves s). pose proof (halves (s-1)).
 assert (A:4<=2^j) by (change (2^2<=2^j);apply Nat.pow_le_mono_r;lia).
 rewrite Nat.pow_succ_r in S0 by lia.
 rewrite out in B by (repeat rewrite Nat.pow_succ_r by lia;lia).
 rewrite paid, quote in B by lia. rewrite paid in B.
 pose proof (double j s (leaves s) H ltac:(lia)).
 pose proof (double j (s-1) (leaves s-1) H ltac:(lia)).
 pose proof (double j (s-1) (leaves (s-1)) H ltac:(lia));lia.
Qed.

Definition repeats b e :=
 match e with
 | 0 => 3*b-1
 | 1 => 2*b
 | 2 => b+2
 | 3 => 4
 | 4 => 1
 | _ => 0
 end.

Theorem early d w m e : 4<=2^S d -> e<=3 -> m<=e ->
 gplay (tpreds (S (S d))) (2^S d) [] w m [1] ->
 2*(2^(S (S (S d)))-1)-1+2*repeats (2^S d) e <=length w.
Proof.
 intros B E M P. destruct e as [|[|[|[|e]]]];cbn [repeats];try lia.
 - replace m with 0 in * by lia.
   pose proof (tree_gap _ _ _ _ P _ (Three.Three.zero (2^S d) (S (S d)))).
   repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - pose proof (complete_tree (S d) _ w m P M) as Q. cbv zeta in Q.
   repeat rewrite Nat.pow_succ_r in * by lia;lia.
 - apply (tree_gap _ _ _ _ P);intros a k x R C; exact (both d 2 B E a k x R ltac:(lia)).
 - apply (tree_gap _ _ _ _ P);intros a k x R C; exact (both d 3 B E a k x R ltac:(lia)).
Qed.

Theorem diminishing b e : 8<=b ->
 2*repeats b (S e)<=repeats b e+repeats b (S (S e)).
Proof. intros;destruct e as [|[|[|[|[|e]]]]];cbn [repeats];lia. Qed.
End Edge.
Print Assumptions Edge.early.
Print Assumptions Edge.four.
Print Assumptions Edge.diminishing.
