(* The table in the paper counts edges. The two branches of a
   height-(S h) tree have height h. *)
From Coq Require Import Lia.
Require Import Totals Least Fast8 Fast9.

Theorem paper :
 threshold 0 3 3 /\ threshold 1 4 5 /\ threshold 2 6 7 /\
 threshold 3 8 9 /\ threshold 4 13 13 /\ threshold 5 18 19 /\
 threshold 6 26 27 /\ threshold 7 36 37 /\ threshold 8 52 53.
Proof.
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height1]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height2]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height3]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height4]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height5]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height6]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height7]|].
 split;[apply least;[vm_compute;lia|vm_compute;lia|exact height8]|].
 apply least;[vm_compute;lia|vm_compute;lia|exact height9].
Qed.
Print Assumptions paper.
