From Coq Require Import Arith.
Require Import ch22_tree_floors TreeView Fold Crossing Sides12 Split12 ReadySplit12 Compact12 Twelve.
Definition clean ms := legal 127 (heap_kids 127) 12 empty ms /\
                       forall u, u<127 -> (run empty ms u = true <-> u=0).
Theorem clean12 : (forall ms, clean ms -> 723 <= length ms) /\
                   (exists ms, clean ms /\ length ms=723).
Proof.
  split.
  - intros ms [L C]. pose proof (proj2 (C 0 (Nat.lt_0_succ _)) eq_refl) as H.
    exact (proj2 (last_root _ _ _ _ _ _ l5 labels_ok coupled ms L H) C).
  - destruct result12 as [L [C D]]. exists clean6_12. exact (conj (conj L C) D).
Qed.
Print Assumptions clean12.
