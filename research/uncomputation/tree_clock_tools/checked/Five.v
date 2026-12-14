From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors TreeView Fold Fast.
Import ListNotations.

Definition exact_times h s r c :=
  bounds h s r c /\
  (exists ms, legal (tree_size h) (heap_kids (tree_size h)) s empty ms /\
              run empty ms 0=true /\ length ms=r) /\
  match c with
  | None => True
  | Some d => exists ms, legal (tree_size h) (heap_kids (tree_size h)) s empty ms /\
                         (forall u, u<tree_size h -> (run empty ms u=true <-> u=0)) /\
                         length ms=d
  end.

Theorem time5_13 : exact_times 5 13 113 (Some 225).
Proof.
  split.
  - intros ys L G. split.
    + change (2*tree_size 5 - 13 <= length ys). now apply tree_reach_floor.
    + intro U. change (4*tree_size 5 - 1 - 2*13 <= length ys).
      apply tree_clean_floor;assumption.
  - split.
    + exists (work5 ++ [0]). exact reach5.
    + exists (work5 ++ [0] ++ rev work5). exact clean5.
Qed.
Print Assumptions time5_13.
