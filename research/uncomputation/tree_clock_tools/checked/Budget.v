From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors Fold.
Require Lower5_8 Nine Six.

(* Restrict the first branch to its own clean stock of eight. Even
   without the spare-place condition on the second, that loses. *)
Theorem wrong_stock :
  (forall xs ys,
    legal 63 (heap_kids 63) 8 empty xs ->
    (forall u, u<63 -> (run empty xs u=true <-> u=0)) ->
    legal 63 (heap_kids 63) 8 empty ys -> run empty ys 0=true ->
    620<=length xs+length ys+1) /\
  (exists ms, legal 127 (heap_kids 127) 9 empty ms /\
              run empty ms 0=true /\ length ms=531) /\
  bounds 5 9 161 (Some 339).
Proof.
  split.
  - intros xs ys L C R H.
    pose proof (proj2 (Lower5_8.lower xs L (proj2 (C 0 ltac:(lia)) eq_refl)) C) as X.
    pose proof (proj1 (Lower5_8.lower ys R H)) as Y.
    change (429<=length xs) in X. lia.
  - split; [exact (proj1 (proj2 Six.time6_9))|exact (proj1 Nine.time5_9)].
Qed.
Print Assumptions wrong_stock.
