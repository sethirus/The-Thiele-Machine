From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors TreeView Crossing Recover Watch.
Require Reserve.

Lemma no_child p : small 6 8 p -> top p=true -> False.
Proof.
  intros [n T] H. destruct (recover 6 8 empty n p T) as (ms&L&U&<-).
  rewrite roots in H. exact (Reserve.no_reservation ms L H).
Qed.

Lemma never_ready h s (none:forall p, small h s p -> top p=true -> False)
  n p : came (S h) (S s) n p -> top p=true -> False.
Proof.
  assert (A:forall m x, level (S h) x -> waiting h s x ->
            trip (S s) x m p -> top p=true -> False).
  { induction m as [|m IH]; intros x X W T F;inversion T;subst.
    - destruct p as [b|[]];discriminate || contradiction.
    - eapply IH;[eapply same_level;[eassumption|exact X]|
         eapply keep_waiting;[exact none|exact X|exact W|eassumption|eassumption]|eassumption|exact F]. }
  apply (A n _ (proj1 (initial (S h)))).
  apply single; [apply initial|pose proof (proj2 (initial (S h)));lia|reflexivity].
Qed.
Theorem minimum_room7 s ms : legal 255 (heap_kids 255) s empty ms ->
  run empty ms 0=true -> 10<=s.
Proof.
  intros L H. destruct (le_dec 10 s);[assumption|].
  pose proof (to_trip 7 s empty ms ltac:(unfold held;rewrite filter_empty;lia) L) as T.
  exfalso. exact (never_ready 6 8 no_child _ _ (widen s 9 _ _ _ T ltac:(lia))
        ltac:(now rewrite roots)).
Qed.
Print Assumptions minimum_room7.
