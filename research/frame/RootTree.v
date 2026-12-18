(* The game on complete binary trees, as the machine of RootGraph.v.

   [tpreds h] lists the predecessors in the tree of height h, the root is
   node 1 and the least room is h + 2 pennies.  The floors and the plays
   are those of ch22_toll.v, TreeHome.v and TreePrices.v.  Here they are
   statements about the total price of the machine's runs.

     tree_loop_free      no node is its own predecessor.
     tree_member         the machine is a member for heights 1 to 133.
     tree_reach_run      some run covers the root for total price at most
                         [price h].
     tree_reach_floor    for h >= 5 every run that covers the root has
                         total price at least 1 + (h - 6).
     tree_reach_exact    for 5 <= h <= 35 the least total price of a run
                         that covers the root is 1 + (h - 6).
     tree_settle_run     some run keeps the root's answer for total price
                         at most [price h] + 1.
     tree_settle_floor   for h >= 5 every run that keeps the root's answer
                         has total price at least 2 + (h - 6).
     tree_floor_at       any floor on the marks of the plays that cover the
                         root is a floor on the total price of the runs that
                         cover it, and that floor plus one is a floor on the
                         runs that keep its answer.
     tree_exact_at       where the game's price is exact, the least total
                         price of a run that covers the root is [price h]
                         and the least total price of a run that keeps its
                         answer is [price h] + 1.  RootTreeAll.v supplies
                         the premise for heights 1 to 133.
     tree_kept_reading_is_paid
                         any reading of the whole state that never falls is
                         raised at a good board only by a priced move. *)
From Coq Require Import List Arith Lia Bool PeanoNat.
Require Import ch22_toll ch22_settle TreeHome TreePrices.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import RootGraph.
Import ListNotations SparePrice.

Definition tree (h : nat) : AxSys bool two_pre := graph (tpreds h) (h + 2) 1.

Theorem tree_loop_free h : loop_free (tpreds h).
Proof.
  intros v hv. unfold tpreds in hv.
  destruct ((v =? 0) || (2 ^ S h <=? v)) eqn:e; [destruct hv|].
  apply orb_false_iff in e. destruct e as [nz _]. apply Nat.eqb_neq in nz.
  destruct (v <? 2 ^ h); simpl in hv; lia.
Qed.

Lemma tree_covers h : 1 <= h <= 133 ->
  exists ms w C, gplay (tpreds h) (h + 2) [] ms w C /\ w <= price h /\ In 1 C.
Proof.
  intro range. destruct (all_upper h range) as (ms & w & C & pl & le & root & _).
  exists ms, w, C. auto.
Qed.

Theorem tree_member h : 1 <= h <= 133 -> ax_thiele (tree h) graph_start.
Proof.
  intro range. destruct (tree_covers h range) as (ms & w & C & pl & _ & root).
  apply graph_member. exists ms, w, C. auto.
Qed.

Theorem tree_reach_run h : 1 <= h <= 133 -> exists tr D r,
  ax_run (X:=tree h) tr ([], false) = (D, r) /\ In 1 D /\
  ax_total (X:=tree h) tr <= price h.
Proof.
  intro range. destruct (tree_covers h range) as (ms & w & C & pl & le & root).
  destruct (gplays_are_runs (tpreds h) (h + 2) 1 _ _ _ _ pl [] false same_nil)
    as (D & run & S & bill).
  exists (map Pebble ms), D, false. split; [exact run|].
  split; [exact (proj1 (proj2 (proj2 S) 1) root) | unfold tree; lia].
Qed.

Theorem tree_reach_floor h : 5 <= h -> forall tr D r,
  ax_run (X:=tree h) tr ([], false) = (D, r) -> In 1 D ->
  1 + (h - 6) <= ax_total (X:=tree h) tr.
Proof.
  intros tall.
  exact (floor_transfers (tpreds h) (h + 2) 1 1 (1 + (h - 6))
           (fun ms w C pl root => outgoing h ms w C tall pl root)).
Qed.

Theorem tree_reach_exact h : 5 <= h <= 35 ->
  (exists tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) /\ In 1 D /\
     ax_total (X:=tree h) tr = 1 + (h - 6)) /\
  (forall tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) -> In 1 D ->
     1 + (h - 6) <= ax_total (X:=tree h) tr).
Proof.
  intro range. split; [|apply tree_reach_floor; lia].
  destruct (tree_reach_run h ltac:(lia)) as (tr & D & r & run & root & le).
  exists tr, D, r. split; [exact run|]. split; [exact root|].
  pose proof (tree_reach_floor h ltac:(lia) tr D r run root) as ge.
  assert (e : price h = 1 + (h - 6)).
  { unfold price. destruct (h <=? 4) eqn:a; [apply Nat.leb_le in a; lia|].
    destruct (h <=? 35) eqn:b; [reflexivity | apply Nat.leb_gt in b; lia]. }
  lia.
Qed.

Theorem tree_settle_run h : 1 <= h <= 133 -> exists tr D,
  ax_run (X:=tree h) tr ([], false) = (D, true) /\
  ax_total (X:=tree h) tr <= price h + 1.
Proof.
  intro range. destruct (tree_covers h range) as (ms & w & C & pl & le & root).
  destruct (settle_run (tpreds h) (h + 2) 1 _ _ _ pl root) as (D & run & bill).
  exists (map Pebble ms ++ [Commit]), D. split; [exact run | unfold tree; lia].
Qed.

Theorem tree_settle_floor h : 5 <= h -> forall tr D,
  ax_run (X:=tree h) tr ([], false) = (D, true) ->
  2 + (h - 6) <= ax_total (X:=tree h) tr.
Proof.
  intros tall tr D run.
  pose proof (settle_floor_transfers (tpreds h) (h + 2) 1 (1 + (h - 6))
                (fun ms w C pl root => outgoing h ms w C tall pl root) tr D run).
  unfold tree. lia.
Qed.

Theorem tree_floor_at h b : floor_at h b ->
  (forall tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) -> In 1 D ->
     b <= ax_total (X:=tree h) tr) /\
  (forall tr D, ax_run (X:=tree h) tr ([], false) = (D, true) ->
     b + 1 <= ax_total (X:=tree h) tr).
Proof.
  intro floor. split.
  - exact (floor_transfers (tpreds h) (h + 2) 1 1 b floor).
  - exact (settle_floor_transfers (tpreds h) (h + 2) 1 b floor).
Qed.

Theorem tree_exact_at h : exact_at h ->
  (exists tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) /\ In 1 D /\
     ax_total (X:=tree h) tr = price h) /\
  (exists tr D, ax_run (X:=tree h) tr ([], false) = (D, true) /\
     ax_total (X:=tree h) tr = price h + 1) /\
  (forall tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) -> In 1 D ->
     price h <= ax_total (X:=tree h) tr) /\
  (forall tr D, ax_run (X:=tree h) tr ([], false) = (D, true) ->
     price h + 1 <= ax_total (X:=tree h) tr).
Proof.
  intros [(ms & w & C & pl & le & root & _) floor].
  pose proof (floor ms w C pl root) as ge.
  assert (e : w = price h) by lia. subst w.
  destruct (tree_floor_at h (price h) floor) as [f1 f2].
  split; [|split; [|split; [exact f1 | exact f2]]].
  - destruct (gplays_are_runs (tpreds h) (h + 2) 1 _ _ _ _ pl [] false same_nil)
      as (D & run & S & bill).
    exists (map Pebble ms), D, false. split; [exact run|].
    split; [exact (proj1 (proj2 (proj2 S) 1) root) | exact bill].
  - destruct (settle_run (tpreds h) (h + 2) 1 _ _ _ pl root) as (D & run & bill).
    exists (map Pebble ms ++ [Commit]), D. split; [exact run | exact bill].
Qed.

Theorem tree_kept_reading_is_paid h (A : Type) (Q : BPre A) (rho : list nat * bool -> A) :
  ax_grows (X:=greread (tpreds h) (h + 2) 1 A Q rho) ->
  forall D r x, ggood (tpreds h) (h + 2) D ->
    ax_exits (X:=greread (tpreds h) (h + 2) 1 A Q rho) (D, r) x -> graph_cost x >= 1.
Proof.
  intro g.
  exact (gevery_kept_reading_is_paid (tpreds h) (h + 2) 1 A Q rho (tree_loop_free h) g).
Qed.

Print Assumptions tree_loop_free.
Print Assumptions tree_member.
Print Assumptions tree_reach_run.
Print Assumptions tree_reach_floor.
Print Assumptions tree_reach_exact.
Print Assumptions tree_settle_run.
Print Assumptions tree_settle_floor.
Print Assumptions tree_floor_at.
Print Assumptions tree_exact_at.
Print Assumptions tree_kept_reading_is_paid.
