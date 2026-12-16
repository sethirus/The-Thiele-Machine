(* A threshold is the first stock attaining the corresponding floor
   among stocks from one through the number of vertices. *)
From Coq Require Import Arith Lia.
Require Import ch22_tree_floors Plan Totals Assign Converse.
Definition threshold h v c :=
 clocks h v c /\
 forall s, 1<=s -> s<=tree_size (S h) ->
 (visits h s -> v<=s) /\ (cleans h s -> c<=s).

Theorem least h v c : v<=tree_size (S h) -> c<=tree_size (S h) ->
 minimum h 0 v /\ minimum h 1 c -> threshold h v c.
Proof.
 intros A B M. split;[apply witness;assumption|].
 destruct M as [[_ V] [_ C]]. intros s P Q.
 rewrite (exact_visit h s Q),(exact_clean h s P Q),<- !room_test.
 split;auto.
Qed.
Print Assumptions least.
