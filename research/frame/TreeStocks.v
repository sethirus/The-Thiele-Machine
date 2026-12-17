(* The conference theorem counts Delta from one. TreeWalk counts
   threshold changes from zero. Its walk uses positive node numbers,
   while ParentClock's statement of the minimum uses the zero-based heap. *)
From Coq Require Import Arith Lia PArith List.
Require Import ch22_tree_walk ParentVisit TimedVisit.
Import TreeWalk.

Module StockIndex.
(* g at index j+1, with the summands in the paper's order. *)
Fixpoint g j : nat :=
 match j with
 | 0 => 0
 | S i => 2 ^ (g i + i) + g i
 end.
Lemma shift j : g j = threshold j.
Proof. induction j; simpl; [reflexivity|now rewrite IHj,Nat.add_comm]. Qed.

Definition price h s := exists j, h<=g j /\
 (forall i, h<=g i -> j<=i) /\ s=h+S j.
Theorem stocks h s : price h s <-> s=h+jumps h+1.
Proof.
 destruct (jumps_is_least h) as [J L].
 split.
 - intros (j & B & Min & E). rewrite shift in B.
   specialize (L j B). specialize (Min (jumps h) ltac:(now rewrite shift)). lia.
 - intros ->. exists (jumps h). repeat split; [now rewrite shift| |lia].
   intros i. rewrite shift. apply L.
Qed.

(* The only imported mathematical fact needed here is stated as a
   premise on the minimum persistent stock at the next height. *)
Theorem visit_minimum h s :
 price (S h) s ->
 ParentClock.least (ParentClock.clean (S h)) s ->
 ParentClock.least (ParentClock.visit h) (VisitPrefix.stock h).
Proof.
 rewrite stocks,ParentClock.least_conversion. unfold VisitPrefix.stock.
 intros E. replace s with (S (S (h+jumps (S h)))) by lia. auto.
Qed.

End StockIndex.
Print Assumptions StockIndex.stocks.
Print Assumptions StockIndex.visit_minimum.
