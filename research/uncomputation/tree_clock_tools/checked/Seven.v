From Coq Require Import Arith Lia Bool List PArith.
Require Import ch22_tree_floors TreeView Fold Crossing NoReturn Recover Watch.
Require Sides Slips9 Six Short10 Spare Handoff.

Lemma no_small h s g l : valid h (S (S s)) g -> ready g l ->
  high_at_top (S s) g l=true ->
  forall p, small h s p -> top p=true -> False.
Proof.
  intros [rep [E K]] [B R] H p [n U] F.
  assert (prop:forall m x i t, rep x i -> offers l i t ->
          nth 0 (loads t) 0<=s -> trip s x m p -> False).
  { induction m as [|m IH];intros x i t X A D P;
      destruct (K _ _ X) as (a&G&[M W]&N);inversion P;subst.
    - destruct (top_peak _ _ _ _ _ _ H G ltac:(congruence) A);lia.
    - match goal with V:tick x ?q |- _ =>
        destruct (N q V ltac:(lia)) as (j&J&Y) end.
      destruct (K _ _ Y) as (b&Q&[O _]&_).
      destruct (proj2 (proj2 (R i a G)) j J) as [L _].
      destruct (L t A) as (v&D'&_&Z).
      pose proof (proj1 (proj2 (R j b Q)) v D').
      specialize (Z 0). eapply IH;[exact Y|exact D'|lia|assumption]. }
  exact (prop n _ _ _ (E 0) B (Nat.le_0_l _) U).
Qed.

Lemma clean_price h s v c : bounds h s v c ->
  forall n p, came h s n p -> top p=true -> load p=1 ->
    match c with Some d => d<=n | None => False end.
Proof.
  intros K n p T H D. destruct (recover h s empty n p T) as (ms&L&<-&<-).
  rewrite roots in H. rewrite total_view in D.
  exact (proj2 (K ms L H) (lone _ _ H D)).
Qed.

Lemma eight_back n p : came 6 9 n p -> top p=true -> load p<=8 -> 532<=n.
Proof.
  intros T H D. destruct (recover 6 9 empty n p T) as (ms&L&<-&<-).
  rewrite roots in H. rewrite total_view in D.
  exact (proj1 Spare.eight_at_finish ms (conj L (conj H D))).
Qed.

Theorem time7_10 :
  (forall ms, legal 255 (heap_kids 255) 10 empty ms ->
        run empty ms 0=true -> 1534<=length ms) /\
  (exists ms, legal 255 (heap_kids 255) 10 empty ms /\
        run empty ms 0=true /\ length ms=1534).
Proof.
  split;[|exists Handoff.reach7_10;exact Handoff.ten_place_visit].
  intros ms L H.
  pose proof (to_trip 7 10 empty ms ltac:(unfold held;rewrite filter_empty;lia) L) as T.
  exact (split_bound 5 7 1001 532
    (no_small 5 7 _ _ Sides.l5 Six.labels_ok Six.needs_eight)
    (clean_price _ _ _ _ (proj1 Short10.time6_10))
    (clean_price _ _ _ _ (proj1 Six.time6_9))
    eight_back _ _ T ltac:(now rewrite roots)).
Qed.
Print Assumptions time7_10.
