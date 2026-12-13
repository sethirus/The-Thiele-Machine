(** An exact reduction, retaining both unproved directions of exclusion
    as explicit goals. No certificate booleans are assumed true. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll TreeHome.
Import ListNotations SparePrice.

Definition price h :=
  if h<=?4 then 0 else if h<=?35 then 1+(h-6)
  else if h<=?66 then h-4 else h-3.

Definition floor_at h b :=
  forall ms w D, gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> b<=w.

Definition exact_at h :=
  affordable h (price h) false /\ floor_at h (price h).

Theorem all_upper h : 1<=h<=133 -> affordable h (price h) false.
Proof.
  intros H. unfold price, affordable.
  destruct (h<=?4) eqn:F.
  - apply Nat.leb_le in F.
    destruct (SmallTreeBudgets.four_small_trees_need_no_marks h ltac:(lia)) as (ms&C&G&R).
    exists ms,0,C;intuition (try discriminate;try lia).
  - apply Nat.leb_gt in F. destruct (h<=?35) eqn:L.
    + apply Nat.leb_le in L. destruct (low_exact h ltac:(lia)) as (C&u&d&R&G&_).
      exists u,(1+(h-6)),C;intuition (try discriminate;try lia).
    + apply Nat.leb_gt in L. destruct (h<=?66) eqn:M.
      * apply Nat.leb_le in M.
        destruct (ReleasedCheckpoint.construction h ltac:(lia)) as (ms&C&w&G&R&W).
        exists ms,w,C;intuition (try discriminate;try lia).
      * destruct (Crown.through_133 h ltac:(lia)) as (ms&w&C&G&R&W).
        exists ms,w,C;intuition (try discriminate;try lia).
Qed.

Lemma propagate base b h :
  6<=base -> base<=h -> floor_at base b -> floor_at h (b+(h-base)).
Proof.
  intros G H A. induction H.
  - replace (b+(base-base)) with b by lia. auto.
  - replace (b+(S m-base)) with (S (b+(m-base))) by lia.
    exact (LastPennyFloor.one_more_level m _ ltac:(lia) IHle).
Qed.

Lemma no_spare h b :
  6<=h<=132 ->
  (floor_at (S h) (S (S b)) <-> ~affordable h b true).
Proof.
  intro H. rewrite <- (price_with_one_spare h b H).
  split.
  - intros F (ms&w&C&G&B&R&_). specialize (F ms w C G R);lia.
  - intros X ms w C G R. destruct (le_dec w (S b));[|lia].
    exfalso;apply X;exists ms,w,C;intuition (try discriminate;try lia).
Qed.

Theorem price_reduction :
  (forall h, 1<=h<=133 -> exact_at h) <->
  (~affordable 35 30 true /\ ~affordable 66 62 true).
Proof.
  rewrite <- (no_spare 35 30 ltac:(lia)), <- (no_spare 66 62 ltac:(lia)).
  split.
  - intro H. split; [exact (proj2 (H 36 ltac:(lia)))|exact (proj2 (H 67 ltac:(lia)))].
  - intros [A B] h H. split;[apply all_upper;auto|].
    unfold price. destruct (h<=?4) eqn:F;[intros ms w D G R;lia|].
    apply Nat.leb_gt in F. destruct (h<=?35) eqn:L.
    + intros ms w D G R. apply (outgoing h ms w D); auto;lia.
    + apply Nat.leb_gt in L. destruct (h<=?66) eqn:M.
      * replace (h-4) with (32+(h-36)) by lia. apply propagate;auto;lia.
      * apply Nat.leb_gt in M. replace (h-3) with (64+(h-67)) by lia.
        apply propagate;auto;lia.
Qed.

Print Assumptions all_upper.
Print Assumptions price_reduction.
