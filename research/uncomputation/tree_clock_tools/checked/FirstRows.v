(* The first three entries of the paper use the same numbered endpoints as Five. *)
From Coq Require Import List.
Require Import ch22_tree_floors TreeView Fold Fast Five.
Require Lower2_4.
Import ListNotations.

Lemma both h s ms xs : paced h s ms -> tidy h s xs ->
  exact_times h s (2*tree_size h-s) (Some (4*tree_size h-1-2*s)).
Proof.
  intros P T. split.
  - intros ys L G. split; [now apply tree_reach_floor|apply tree_clean_floor;assumption].
  - split; [exists ms|exists xs];assumption.
Qed.

Theorem time1_3 : exact_times 1 3 3 (Some 5).
Proof.
  apply (both 1 3 [1;2;0] [1;2;0;2;1]).
  - split; [apply start_count|split];vm_compute;reflexivity.
  - split; [apply start_count|split; [apply alone_check|]];vm_compute;reflexivity.
Qed.
Print Assumptions time1_3.

Theorem time2_4 : exact_times 2 4 10 None.
Proof.
  split; [exact Lower2_4.lower|]. split; [|exact I].
  exists [3;4;1;3;4;5;6;2;5;0].
  split; [apply start_count|split];vm_compute;reflexivity.
Qed.
Print Assumptions time2_4.

Definition before := [3;4;1;3;4;5;6;2].

Theorem time2_5 : exact_times 2 5 9 (Some 17).
Proof.
  apply (both 2 5 (before ++ [0]) (before ++ [0] ++ rev before)).
  - split; [apply start_count|split];vm_compute;reflexivity.
  - split; [apply start_count|split; [apply alone_check|]];vm_compute;reflexivity.
Qed.
Print Assumptions time2_5.
