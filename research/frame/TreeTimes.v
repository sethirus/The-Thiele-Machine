(* Identify the room in the two timed walks with the published index. *)
From Coq Require Import Arith Lia PArith List.
Require Import ch22_tree_walk TimedVisit TreeStocks.
Import TreeWalk StockIndex.
Module TreeTimes.
Theorem clean_time h s : price h s ->
 exists b, play h s empty 0 (clean h 1%positive)=Some (b,1) /\
   (forall u,b u=Pos.eqb u 1) /\ length (clean h 1%positive)=clock h.
Proof.
 rewrite stocks. intros ->.
 destruct (tree_walk_legal_and_clean h) as (b&E&F).
 exists b. split;[exact E|]. split;[exact F|apply tree_walk_length].
Qed.

Theorem early_visit h s : price (S h) s ->
 exists b n, play h (s-2) empty 0 (VisitPrefix.visit h)=Some (b,n) /\
   b 1%positive=true /\ n<=s-2 /\
   (S h<>g (jumps (S h)) -> n<s-2) /\
   2 * length (VisitPrefix.visit h)<clock (S h).
Proof.
 rewrite stocks, shift. intro E.
 destruct (VisitPrefix.visit_room_and_time h) as (b&n&P&R&N&[F _]&T&_).
 replace (s-2) with (VisitPrefix.stock h) by (unfold VisitPrefix.stock;lia).
 exists b,n. repeat split;auto. intros Z. lia.
Qed.

Example printed_exponent : (3^200 < 2^317)%positive.
Proof. vm_compute. reflexivity. Qed.
End TreeTimes.
Print Assumptions TreeTimes.clean_time.
Print Assumptions TreeTimes.early_visit.
Print Assumptions TreeTimes.printed_exponent.
