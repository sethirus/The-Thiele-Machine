(* Apply the verified two-route price. The earlier numerical lower
   bounds are independently checked by the tree partitions. *)
From Coq Require Import List.
Require Import ch22_tree_floors TreeView Fold Watch Meeting CleanSeven SevenPrice Match.
Import Routes.

Theorem reduced
 (none:forall p,small 5 7 p -> top p=true -> False)
 (e8:bounds 5 8 190 (Some 429)) (e9:bounds 5 9 161 (Some 339))
 (e10:bounds 5 10 140 (Some 295)) (e11:bounds 5 11 125 (Some 261))
 (n9:bounds 6 9 531 None) (n10:bounds 6 10 402 (Some 1001))
 (n11:forall ms,legal 127 (heap_kids 127) 11 empty ms /\
      (forall u,u<127 -> (run empty ms u=true <-> u=0)) -> 783<=length ms) :
 shared 6 9 1004 /\
 (legal 255 (heap_kids 255) 11 empty finish7 /\
   (forall u,u<255 -> (run empty finish7 u=true <-> u=0)) /\
   length finish7=2789) /\
 (forall ms,legal 255 (heap_kids 255) 11 empty ms ->
    (forall u,u<255 -> (run empty ms u=true <-> u=0)) -> 2789<=length ms).
Proof. exact (combined none shared5 e8 e9 e10 e11 n9 n10 n11). Qed.
Print Assumptions reduced.
