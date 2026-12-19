(* The room thresholds of the tree game, as statements about the runs of
   the machine of RootGraph.v.  [tree_room h s] is the penny game on the
   complete binary tree of height [h] with [s] places, the answer at the
   root (node 1) copied into the record by a priced Commit.
     room_floor        for h >= 1, a run that covers the root, at any total
                       price, needs h + 2 places.  From
                       a_tree_takes_two_more_than_its_height (ch22_toll.v).
     room_attained     with h + 2 places some run covers the root, for every
                       h >= 1.  From with_marks (VisitRoom.v).
     free_room         for 1 <= h <= 132, a run of total price 0 covers the
                       root exactly when the room is at least [stock h]:
                       h + 2 through height 4 and h + 3 from height 5 on.
                       From exact_visit (VisitRoom.v).
   The thresholds are the game's own theorems.  The machine adds that a
   run's total price is the marks of the play it follows. *)
From Coq Require Import List Arith Lia.
Require Import ch22_toll ch22_settle.
From Kernel Require Import AxCore.
Require Import RootGraph VisitRoom.
Import ListNotations.

Definition tree_room (h s : nat) : AxSys bool two_pre := graph (tpreds h) s 1.

Theorem room_floor h s : 1 <= h -> forall tr D r,
  ax_run (X:=tree_room h s) tr ([], false) = (D, r) -> In 1 D -> h + 2 <= s.
Proof.
  intros pos tr D r run root.
  destruct (gruns_are_plays (tpreds h) s 1 tr [] [] false D r same_nil run)
    as (ms & w & C & pl & S & _).
  exact (a_tree_takes_two_more_than_its_height h s ms w C pos pl
           (proj2 (proj2 (proj2 S) 1) root)).
Qed.

Theorem room_attained h : 1 <= h -> exists tr D r,
  ax_run (X:=tree_room h (h + 2)) tr ([], false) = (D, r) /\ In 1 D.
Proof.
  intro pos. destruct (with_marks h pos) as (ms & w & C & pl & root).
  destruct (gplays_are_runs (tpreds h) (h + 2) 1 _ _ _ _ pl [] false same_nil)
    as (D & run & S & _).
  exists (map Pebble ms), D, false. split; [exact run|].
  exact (proj1 (proj2 (proj2 S) 1) root).
Qed.

Theorem free_room h : 1 <= h <= 132 -> forall s,
  (exists tr D r, ax_run (X:=tree_room h s) tr ([], false) = (D, r) /\ In 1 D /\
     ax_total (X:=tree_room h s) tr = 0) <-> stock h <= s.
Proof.
  intros range s. rewrite <- (exact_visit h range s). split.
  - intros (tr & D & r & run & root & free).
    destruct (gruns_are_plays (tpreds h) s 1 tr [] [] false D r same_nil run)
      as (ms & w & C & pl & S & le).
    assert (w = 0) by (unfold tree_room in free; lia). subst w.
    exists ms, C. split; [exact pl | exact (proj2 (proj2 (proj2 S) 1) root)].
  - intros (ms & C & pl & root).
    destruct (gplays_are_runs (tpreds h) s 1 _ _ _ _ pl [] false same_nil)
      as (D & run & S & bill).
    exists (map Pebble ms), D, false. split; [exact run|].
    split; [exact (proj1 (proj2 (proj2 S) 1) root) | exact bill].
Qed.

Print Assumptions room_floor.
Print Assumptions room_attained.
Print Assumptions free_room.
