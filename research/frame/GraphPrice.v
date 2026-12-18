(** The card and the table of the pebble game on any graph.

    RootGraph.v writes a price on each move of the pebble game on a graph
    by hand: 1 on a paid lift (Merge) and on Commit, 0 on placing or
    lifting a pebble whose predecessors are covered.  Forced.v reads a
    price from a table: 1 on a move that sends two different states to
    one.  This file compares the two on every graph in which no node is
    its own predecessor, for any room [sp] and any target, as
    StripPrice.v does for the strip.  The tree of RootTree.v is one such
    graph.

    The states compared are the good ones of RootGraph.v: the pebbled
    nodes listed in rising order, no source pebbled, at most [sp]
    pebbles.  Every board met in a play from the empty board is good.

      the_card_price_is_the_table_price
                           a move with 0 on its card sends no two good
                           states to one; a move with 1 on its card that
                           changes some good state sends two different
                           good states to one.
      the_table_prices_exactly_the_priced_moves_that_act
                           a move sends two different good states to one
                           exactly when its card says 1 and it changes
                           some good state.
      a_paid_lift_acts_exactly
                           a paid lift of node v changes some good state
                           exactly when there is a slot, v is not a
                           source and some predecessor of v is not a
                           source.
      commit_acts_exactly  Commit changes some good state exactly when
                           there is a slot and the target is not a
                           source.
      the_tree_card_is_its_table
                           the first result for the tree of every
                           height.

    So the card and the table agree on every move that does anything.
    The card still says 1 on a paid lift or a Commit that can never
    change a good state. *)
From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
Require Import ch22_toll ch22_settle TreeHome TreePrices.
Require Import RootGraph RootTree.
Import ListNotations.

Section Price.
Variable preds : nat -> list nat.
Variables (sp target : nat).

Definition good_state (s : list nat * bool) : Prop := ggood preds sp (fst s).
Definition press (s : list nat * bool) (x : xmove) := graph_step preds sp target s x.

Definition one_to_one (x : xmove) : Prop :=
  forall s t, good_state s -> good_state t -> press s x = press t x -> s = t.
Definition two_to_one (x : xmove) : Prop :=
  exists s t, good_state s /\ good_state t /\ s <> t /\ press s x = press t x.
Definition acts (x : xmove) : Prop :=
  exists s, good_state s /\ press s x <> s.

Lemma state_eq_dec (s t : list nat * bool) : {s = t} + {s <> t}.
Proof. decide equality; [apply bool_dec | apply list_eq_dec, Nat.eq_dec]. Defined.

Lemma wipe_press C r v :
  press (C, r) (Pebble (Merge v)) =
  (if g_wipe preds v C then del v C else C, r).
Proof. reflexivity. Qed.

Lemma commit_press C r :
  press (C, r) Commit = if existsb (Nat.eqb target) C then (C, true) else (C, r).
Proof. reflexivity. Qed.

Lemma free_is_one_to_one (nl : loop_free preds) x :
  graph_cost x = 0 -> one_to_one x.
Proof.
  destruct x as [m|]; [|discriminate]. intros free [C r] [D q] gs gt e.
  unfold press, graph_step in e. simpl in e. injection e as e1 e2.
  rewrite (gfree_keeps_apart preds sp C D m nl gs gt free e1), e2. reflexivity.
Qed.

Lemma priced_and_acting_merges x : graph_cost x = 1 -> acts x -> two_to_one x.
Proof.
  destruct x as [[v|v|v]|]; try discriminate; intros _ [[C r] [g ch]].
  - rewrite wipe_press in ch. destruct (g_wipe preds v C) eqn:w; [|congruence].
    pose proof (proj1 (g_wipe_spec preds v C) w) as [inv gap].
    destruct (gwipe_merges preds sp v C inv gap) as [ne same].
    exists (C, r), (del v C, r). split; [exact g|]. split.
    + unfold good_state. simpl.
      pose proof (gboard_good preds sp C (Merge v) g) as gg.
      simpl in gg. rewrite w in gg. exact gg.
    + split; [intro e; injection e as e; exact (ne e)|].
      unfold press, graph_step. cbn [fst snd]. rewrite same. reflexivity.
  - rewrite commit_press in ch.
    destruct (existsb (Nat.eqb target) C) eqn:e; [|congruence].
    destruct r; [congruence|].
    exists (C, false), (C, true). split; [exact g|]. split; [exact g|].
    split; [discriminate|]. rewrite !commit_press, e. reflexivity.
Qed.

Theorem the_card_price_is_the_table_price (nl : loop_free preds) x :
  (graph_cost x = 0 -> one_to_one x) /\ (graph_cost x = 1 -> acts x -> two_to_one x).
Proof. split; [apply free_is_one_to_one, nl | apply priced_and_acting_merges]. Qed.

Theorem the_table_prices_exactly_the_priced_moves_that_act (nl : loop_free preds) x :
  two_to_one x <-> graph_cost x = 1 /\ acts x.
Proof.
  split; [|intros [c a]; exact (priced_and_acting_merges x c a)].
  intros [s [t [gs [gt [ne e]]]]].
  assert (c : graph_cost x = 1).
  { destruct x as [[v|v|v]|];
      [ exfalso; apply ne; exact (free_is_one_to_one nl (Pebble (Place v)) eq_refl s t gs gt e)
      | exfalso; apply ne; exact (free_is_one_to_one nl (Pebble (Unplace v)) eq_refl s t gs gt e)
      | reflexivity | reflexivity ]. }
  split; [exact c|].
  destruct (state_eq_dec (press s x) s) as [fs|fs]; [|exists s; auto].
  exists t. split; [exact gt|]. intro ft. apply ne. congruence.
Qed.

Lemma good_single v : 1 <= sp -> preds v <> [] -> ggood preds sp [v].
Proof.
  intros room notsource. split; [repeat constructor|]. split.
  - intros x [<-|[]]. exact notsource.
  - simpl. lia.
Qed.

Theorem a_paid_lift_acts_exactly (nl : loop_free preds) v :
  acts (Pebble (Merge v)) <->
  1 <= sp /\ preds v <> [] /\ exists u, In u (preds v) /\ preds u <> [].
Proof.
  split.
  - intros [[C r] [g ch]]. rewrite wipe_press in ch.
    destruct (g_wipe preds v C) eqn:w; [|congruence].
    apply g_wipe_spec in w. destruct w as [inv [u [inu unc]]].
    destruct g as [_ [nosource room]].
    split; [destruct C; [contradiction|simpl in room; lia]|].
    split; [exact (nosource v inv)|].
    exists u. split; [exact inu|]. intro src. apply unc. left. exact src.
  - intros [room [notsource [u [inu ns]]]].
    exists ([v], false). split; [exact (good_single v room notsource)|].
    rewrite wipe_press.
    assert (w : g_wipe preds v [v] = true).
    { apply g_wipe_spec. split; [left; reflexivity|].
      exists u. split; [exact inu|]. intros [src|[e|[]]]; [exact (ns src)|].
      subst u. exact (nl v inu). }
    rewrite w. simpl. rewrite Nat.eqb_refl. discriminate.
Qed.

Theorem commit_acts_exactly :
  acts Commit <-> 1 <= sp /\ preds target <> [].
Proof.
  split.
  - intros [[C r] [g ch]]. rewrite commit_press in ch.
    destruct (existsb (Nat.eqb target) C) eqn:e; [|congruence].
    apply existsb_exists in e. destruct e as [y [iny eq]]. apply Nat.eqb_eq in eq. subst y.
    destruct g as [_ [nosource room]].
    split; [destruct C; [contradiction|simpl in room; lia]|exact (nosource target iny)].
  - intros [room notsource]. exists ([target], false).
    split; [exact (good_single target room notsource)|].
    rewrite commit_press. simpl. rewrite Nat.eqb_refl. discriminate.
Qed.

End Price.

(** The tree of every height. *)
Theorem the_tree_card_is_its_table h x :
  (graph_cost x = 0 -> one_to_one (tpreds h) (h + 2) 1 x) /\
  (graph_cost x = 1 -> acts (tpreds h) (h + 2) 1 x -> two_to_one (tpreds h) (h + 2) 1 x).
Proof. apply the_card_price_is_the_table_price, tree_loop_free. Qed.

Print Assumptions the_card_price_is_the_table_price.
Print Assumptions the_table_prices_exactly_the_priced_moves_that_act.
Print Assumptions a_paid_lift_acts_exactly.
Print Assumptions commit_acts_exactly.
Print Assumptions the_tree_card_is_its_table.
