(* The twelve-square example, including every subsequent deadline. *)
From Coq Require Import Arith List Lia Permutation Sorted.
Require Import ch22_toll ch22_settle.
Import ListNotations.

(* The small deadline example. Explicit elimination of every anchor, even
   when the play itself may have visited squares above the target. *)
Definition at_most n s t m := exists d, three_plays n s m d /\ d <= t.

Lemma four_cheap m t : m <= 3 ->
  (at_most 12 4 t m <->
      match m with 0 => 48 | 1 => 34 | 2 => 28 | _ => 24 end <= t).
Proof.
  intros H. unfold at_most. split.
  - intros (d & [[ [A B] T]|[[ [A B] T]|(a & U & V & [A B] & [C D] & T)]] & E).
    + vm_compute in T. destruct m as [|[|[|m]]]; lia.
    + destruct m as [|[|[|[|m]]]]; try lia; vm_compute in B,T; lia.
    + destruct a as [|[|[|[|[|[|[|[|[|[|[|[|a]]]]]]]]]]]]; try lia;
        destruct m as [|[|[|[|m]]]]; try lia; vm_compute in B,D,T; lia.
  - destruct m as [|[|[|[|m]]]]; try lia; intros T.
    + exists 48. split; [left; vm_compute; lia|exact T].
    + exists 34. split; [right; right; exists 7; vm_compute; lia|exact T].
    + exists 28. split; [right; right; exists 9; vm_compute; lia|exact T].
    + exists 24. split; [right; left; vm_compute; lia|exact T].
Qed.

Definition clean_time m t :=
  exists ms b, play 4 [] ms b [12] /\ b <= m /\ length ms <= t.

Lemma four_clean m t : m <= 3 ->
  (clean_time m t <->
   match m with 0 => False | 1 => 35 <= t | 2 => 27 <= t | _ => 23 <= t end).
Proof.
  intro H. destruct (Cl_is_the_clean_time 3 m 12) as [lower upper].
  assert (E : clean_time m t <-> Cl_ok 12 4 m /\ Cl 12 4 m <= t).
  { split.
    - intros (ms & b & P & C & T). destruct (lower _ _ P C) as [A B].
      split; [assumption|lia].
    - intros [A B]. destruct (upper A) as (ms & b & P & C & T).
      exists ms,b. split; [assumption|lia]. }
  rewrite E. destruct m as [|[|[|[|m]]]]; try lia; vm_compute; lia.
Qed.

Definition first_budget (Q : nat -> Prop) b := Q b /\ forall x, x < b -> ~ Q x.
Theorem change_twice t : 34 <= t ->
  first_budget (fun m => exists d, settle_in 4 m 12 d /\ d <= t)
    (if t <? 48 then 1 else 0) /\
  first_budget (fun m => clean_time m (t-1))
    (if t <? 36 then 2 else 1).
Proof.
  intro T. unfold first_budget. split.
  - destruct (t <? 48) eqn:E.
    + apply Nat.ltb_lt in E. split.
      * apply settle_within. apply (proj2 (four_cheap 1 t ltac:(lia))). lia.
      * intros x X H. assert (x=0) by lia. subst.
        apply settle_within in H. apply (proj1 (four_cheap 0 t ltac:(lia))) in H. lia.
    + apply Nat.ltb_ge in E. split; [|lia].
      apply settle_within. apply (proj2 (four_cheap 0 t ltac:(lia))). lia.
  - destruct (t <? 36) eqn:E.
    + apply Nat.ltb_lt in E. split.
      * apply four_clean; lia.
      * intros x X H. apply (proj1 (four_clean x _ ltac:(lia))) in H.
        destruct x as [|[|x]]; lia.
    + apply Nat.ltb_ge in E. split.
      * apply four_clean; lia.
      * intros x X H. assert (x=0) by lia. subst.
        apply (proj1 (four_clean 0 _ ltac:(lia))) in H. contradiction.
Qed.
Print Assumptions four_cheap.
Print Assumptions four_clean.
Print Assumptions change_twice.
