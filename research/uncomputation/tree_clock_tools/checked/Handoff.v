From Coq Require Import List Arith.
Require Import ch22_tree_floors Fast Visit Both.
Import ListNotations.

(* The smallest visit uses the first three moves of the five-move cleanup. *)
Theorem first_three :
  legal 3 (heap_kids 3) 3 empty [1;2;0] /\ run empty [1;2;0] 0 = true /\
  length [1;2;0]=3 /\
  forall ms, legal 3 (heap_kids 3) 3 empty ms -> run empty ms 0=true -> 3<=length ms.
Proof.
  split;[apply start_count;reflexivity|].
  split;[reflexivity|]. split;[reflexivity|].
  intros ms L H. exact (tree_reach_floor 1 3 ms L H).
Qed.
Print Assumptions first_three.

(* Prepend a left or right turn to the binary address of a local vertex.
   Replay every resulting move directly in the large tree. *)
Definition prefix (right:bool) v :=
  v + (if right then 2 else 1) * 2 ^ Nat.log2 (S v).
Definition reach7_10 :=
  map (prefix false) clean6_10 ++ map (prefix true) (reach6_9 ++ [14]) ++ [0].
Theorem ten_place_visit :
  legal 255 (heap_kids 255) 10 empty reach7_10 /\
  run empty reach7_10 0=true /\ length reach7_10=1534.
Proof.
  split;[apply start_count;vm_compute;reflexivity|].
  split;vm_compute;reflexivity.
Qed.
Print Assumptions ten_place_visit.
