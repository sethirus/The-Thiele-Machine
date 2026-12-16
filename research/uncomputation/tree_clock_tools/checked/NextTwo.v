(* Extra slots change which leaves have to be borrowed twice. *)
From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors Thirteen.
Import ListNotations.

Definition opening (miss : nat) :=
 little_tree 7 0 ++ little_tree 8 0 ++ little_tree 9 (miss-1) ++ little_tree 10 miss.

(* Omit selected lift/replace pairs from the 121 right moves. *)
Definition omit (i:nat) (w:list nat) := firstn (i-1) w ++ skipn i w.
Definition add_one := omit 11 (omit 46 start_right).
Definition add_two := omit 11 (omit 15 (omit 46 (omit 79 start_right))).

Definition there17 := opening 1 ++ add_one ++ [3;4;1;4;2].
Definition back17 := opening 2 ++ start_right ++ [3;4;1;4;2].
Definition there18 := opening 0 ++ add_two ++ [3;4;1;2].
Definition back18 := opening 1 ++ add_one ++ [3;4;1;2].

Definition finishes s w k :=
 legal (tree_size 6) (heap_kids (tree_size 6)) s empty w /\
 (forall u, u < tree_size 6 -> (run empty w u = true <-> u = 0)) /\ length w=k.

Theorem seventeen : finishes 17 (there17 ++ [0] ++ rev back17) 491.
Proof.
 split; [apply legalb_sound; vm_compute; reflexivity|].
 split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.

Theorem eighteen : finishes 18 (there18 ++ [0] ++ rev back18) 479.
Proof.
 split; [apply legalb_sound; vm_compute; reflexivity|].
 split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.

(* The next two comparisons do not need an exact optimum at 17. *)
Theorem two_savings (a b c:nat) :
 a=511 -> 473<=b -> b<=491 -> 471<=c -> a-b<=557-a /\ b-c<=a-b.
Proof. lia. Qed.

Print Assumptions seventeen.
Print Assumptions eighteen.
Print Assumptions two_savings.
