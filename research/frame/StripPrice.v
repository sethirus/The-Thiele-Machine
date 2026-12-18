(** The strip game's card and the strip game's table, at every size.

    RootStrip.v writes a price on each move of the strip game by hand:
    1 on a paid lift, 1 on Commit and 0 on placing or lifting a penny
    whose left neighbour is held.  Forced.v reads a price from a table:
    1 on a move that sends two different states to one state and 0 on a
    move that never does.  This file compares the two on the strip, for
    any number of slots [sp] and any answer square [N].

    The states compared are the good ones.  A board is good when its
    squares are listed in strictly rising order, every square is at
    least 1 and there are at most [sp] pennies.  Every board met in a
    play from the empty board is good.  The condition is needed, since
    off the good boards a free move merges.

      a_free_move_merges_no_good_boards
                           placing and lifting are one to one on good
                           boards.
      off_the_good_boards_a_free_move_merges
                           the same move sends [1; 1] and [1] to one.
      good_boards_stay_good
                           no move leaves the good boards.
      a_paid_lift_merges   with a slot to use and a square from 2 up, a
                           paid lift sends two different good boards to
                           one.
      a_paid_lift_merges_only_pairs
                           two good boards a paid lift sends to one are
                           the same board, or one is the other with the
                           lifted penny taken off.
      a_paid_lift_sends_no_three_to_one
                           of three good boards a paid lift sends to
                           one, two are the same board.
      the_card_price_is_the_table_price
                           on the machine: a move with 0 on its card is
                           one to one, and a move with 1 on its card
                           that changes some good state sends two
                           different good states to one.
      the_table_prices_exactly_the_priced_moves_that_act
                           a move sends two different good states to one
                           exactly when its card says 1 and it changes
                           some good state.
      a_lift_acts_from_square_two
                           a paid lift changes some good state exactly
                           when there is a slot and the square is 2 or
                           more.
      commit_acts_when_the_answer_fits
                           Commit changes some good state exactly when
                           there is a slot and the answer square is 1 or
                           more.
      the_card_charges_an_idle_lift
                           a paid lift of square 0 or 1 has 1 on its
                           card and changes no state at all.

    So the card and the table agree on every move that does anything.
    They differ only on moves that do nothing: the card still says 1 on
    a lift of square 0 or 1, on every lift and on Commit when there are
    no slots, and on Commit when the answer square is 0. *)

From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
Require Import ch22_toll ch22_settle.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import RootStrip.
Import ListNotations.

Section Price.
Variables (sp N : nat).

(** Boards. *)

Lemma lift_eq k c :
  board_move sp c (Merge k) = if can_wipe k c then del k c else c.
Proof. reflexivity. Qed.

Lemma good_single k : 1 <= sp -> 1 <= k -> good sp [k].
Proof.
  intros room pos. split; [repeat constructor|].
  split; [intros x [<-|[]]; exact pos | simpl; exact room].
Qed.

Lemma lift_single k : 2 <= k -> board_move sp [k] (Merge k) = [].
Proof.
  intro two. rewrite lift_eq.
  assert (yes : can_wipe k [k] = true).
  { apply can_wipe_spec. split; [left; reflexivity|].
    split; [exact two | intros [e|[]]; lia]. }
  rewrite yes. unfold del. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma not_in_del k c : ~ In k (del k c).
Proof. intro h. apply in_del in h. tauto. Qed.

(** Placing and lifting merge nothing on good boards. *)
Theorem a_free_move_merges_no_good_boards k a b :
  good sp a -> good sp b -> flip sp k a = flip sp k b -> a = b.
Proof.
  intros ga gb e. exact (free_keeps_apart sp a b (Place k) ga gb eq_refl e).
Qed.

(** The board [1; 1] lists a square twice, so it is not good. *)
Theorem off_the_good_boards_a_free_move_merges :
  [1; 1] <> [1] /\ flip sp 1 [1; 1] = flip sp 1 [1].
Proof. split; [discriminate | reflexivity]. Qed.

Theorem good_boards_stay_good c m : good sp c -> good sp (board_move sp c m).
Proof.
  intro g. destruct (board_mstep sp c m) as [idle|(m' & w & hm & _)].
  - rewrite idle. exact g.
  - exact (mstep_good _ _ _ _ _ hm g).
Qed.

(** A paid lift merges. *)
Theorem a_paid_lift_merges k : 1 <= sp -> 2 <= k ->
  exists a b, good sp a /\ good sp b /\ a <> b /\
    board_move sp a (Merge k) = board_move sp b (Merge k).
Proof.
  intros room two. exists [k], [].
  split; [apply good_single; lia|]. split; [apply good_empty|].
  split; [discriminate|]. rewrite (lift_single k two). reflexivity.
Qed.

(** A paid lift merges only a board with the same board less one penny. *)
Theorem a_paid_lift_merges_only_pairs k a b : good sp a -> good sp b ->
  board_move sp a (Merge k) = board_move sp b (Merge k) ->
  a = b \/ (In k b /\ a = del k b) \/ (In k a /\ b = del k a).
Proof.
  intros (sa & _ & _) (sb & _ & _). rewrite !lift_eq.
  destruct (can_wipe k a) eqn:ea; destruct (can_wipe k b) eqn:eb; intro e.
  - apply can_wipe_spec in ea. apply can_wipe_spec in eb.
    destruct ea as (ia & _). destruct eb as (ib & _). left.
    transitivity (ins k (del k a)); [symmetry; apply ins_del; assumption|].
    rewrite e. apply ins_del; assumption.
  - apply can_wipe_spec in ea. destruct ea as (ia & _).
    right. right. split; [exact ia | symmetry; exact e].
  - apply can_wipe_spec in eb. destruct eb as (ib & _).
    right. left. split; [exact ib | exact e].
  - left. exact e.
Qed.

Theorem a_paid_lift_sends_no_three_to_one k a b c :
  good sp a -> good sp b -> good sp c ->
  board_move sp a (Merge k) = board_move sp b (Merge k) ->
  board_move sp b (Merge k) = board_move sp c (Merge k) ->
  a = b \/ b = c \/ a = c.
Proof.
  intros ga gb gc ab bc.
  destruct (a_paid_lift_merges_only_pairs k a b ga gb ab)
    as [e|[(ib & e)|(ia & e)]]; [left; exact e| |].
  - destruct (a_paid_lift_merges_only_pairs k b c gb gc bc)
      as [f|[(_ & f)|(_ & f)]]; [right; left; exact f| |].
    + exfalso. rewrite f in ib. exact (not_in_del k c ib).
    + right. right. rewrite e, f. reflexivity.
  - destruct (a_paid_lift_merges_only_pairs k a c ga gc (eq_trans ab bc))
      as [f|[(_ & f)|(_ & f)]]; [right; right; exact f| |].
    + exfalso. rewrite f in ia. exact (not_in_del k c ia).
    + right. left. rewrite e, f. reflexivity.
Qed.

(** The machine. *)

Notation card := (ax_cost bool two_pre (strip sp N)).
Notation press := (ax_step bool two_pre (strip sp N)).

Definition good_state (s : list nat * bool) : Prop := good sp (fst s).

Definition one_to_one (x : xmove) : Prop :=
  forall s t, good_state s -> good_state t -> press s x = press t x -> s = t.

Definition two_to_one (x : xmove) : Prop :=
  exists s t, good_state s /\ good_state t /\ s <> t /\ press s x = press t x.

Definition acts (x : xmove) : Prop :=
  exists s, good_state s /\ press s x <> s.

Lemma press_pebble c r m : press (c, r) (Pebble m) = (board_move sp c m, r).
Proof. reflexivity. Qed.

Lemma press_commit s : press s Commit = commit_map N s.
Proof. reflexivity. Qed.

Lemma commit_cases s :
  (In N (fst s) /\ commit_map N s = (fst s, true)) \/
  (~ In N (fst s) /\ commit_map N s = s).
Proof.
  unfold commit_map. destruct (existsb (Nat.eqb N) (fst s)) eqn:e.
  - left. split; [|reflexivity]. apply existsb_exists in e.
    destruct e as (y & hy & ey). apply Nat.eqb_eq in ey. subst y. exact hy.
  - right. split; [|reflexivity]. intro hin.
    assert (yes : existsb (Nat.eqb N) (fst s) = true).
    { apply existsb_exists. exists N. split; [exact hin | apply Nat.eqb_refl]. }
    rewrite yes in e. discriminate.
Qed.

Lemma good_states_stay_good s x : good_state s -> good_state (press s x).
Proof.
  destruct s as [c r]. intro g. destruct x as [m|].
  - rewrite press_pebble. exact (good_boards_stay_good c m g).
  - rewrite press_commit.
    destruct (commit_cases (c, r)) as [(_ & e)|(_ & e)]; rewrite e; exact g.
Qed.

Lemma free_or_priced x : card x = 0 \/ card x = 1.
Proof. destruct x as [[k|k|k]|]; simpl; auto. Qed.

(** A priced move pressed twice is the move pressed once. *)
Lemma priced_twice x s : card x = 1 -> press (press s x) x = press s x.
Proof.
  destruct s as [c r]. destruct x as [[k|k|k]|]; intro priced;
    try discriminate priced.
  - rewrite !press_pebble. f_equal. rewrite !lift_eq.
    destruct (can_wipe k c) eqn:e; [|rewrite e; reflexivity].
    assert (no : can_wipe k (del k c) = false).
    { destruct (can_wipe k (del k c)) eqn:f; [|reflexivity].
      apply can_wipe_spec in f. destruct f as (h & _).
      exfalso. exact (not_in_del k c h). }
    rewrite no. reflexivity.
  - rewrite !press_commit.
    destruct (commit_cases (c, r)) as [(hin & e)|(_ & e)]; rewrite e.
    + apply (commit_in N c true hin).
    + exact e.
Qed.

Lemma state_eq_dec (s t : list nat * bool) : {s = t} + {s <> t}.
Proof.
  decide equality; [apply bool_dec | apply list_eq_dec, Nat.eq_dec].
Qed.

Lemma free_is_one_to_one x : card x = 0 -> one_to_one x.
Proof.
  intros free [a r] [b q] ga gb e.
  destruct x as [m|]; [|discriminate free].
  rewrite !press_pebble in e. injection e as e1 e2.
  rewrite (free_keeps_apart sp a b m ga gb free e1), e2. reflexivity.
Qed.

Lemma priced_and_acting_merges x : card x = 1 -> acts x -> two_to_one x.
Proof.
  intros priced (s & g & moved). exists s, (press s x).
  split; [exact g|]. split; [apply good_states_stay_good; exact g|].
  split; [intro e; apply moved; symmetry; exact e|].
  symmetry. apply priced_twice. exact priced.
Qed.

Lemma merging_acts x : two_to_one x -> acts x.
Proof.
  intros (s & t & gs & gt & ne & e).
  destruct (state_eq_dec (press s x) s) as [same|moved].
  - exists t. split; [exact gt|]. intro still. apply ne.
    rewrite <- same, e. exact still.
  - exists s. split; assumption.
Qed.

(** The card against the table. *)
Theorem the_card_price_is_the_table_price x :
  (card x = 0 -> one_to_one x) /\ (card x = 1 -> acts x -> two_to_one x).
Proof. split; [apply free_is_one_to_one | apply priced_and_acting_merges]. Qed.

Theorem the_table_prices_exactly_the_priced_moves_that_act x :
  two_to_one x <-> card x = 1 /\ acts x.
Proof.
  split.
  - intro merged. split; [|apply merging_acts; exact merged].
    destruct (free_or_priced x) as [free|priced]; [|exact priced].
    exfalso. destruct merged as (s & t & gs & gt & ne & e).
    exact (ne (free_is_one_to_one x free s t gs gt e)).
  - intros [priced moved]. apply priced_and_acting_merges; assumption.
Qed.

(** Which priced moves act. *)
Theorem a_lift_acts_from_square_two k :
  acts (Pebble (Merge k)) <-> 1 <= sp /\ 2 <= k.
Proof.
  split.
  - intros ([c r] & (_ & _ & len) & moved). rewrite press_pebble, lift_eq in moved.
    destruct (can_wipe k c) eqn:e; [|exfalso; apply moved; reflexivity].
    apply can_wipe_spec in e. destruct e as (hin & two & _).
    split; [|exact two]. destruct c as [|y c]; [destruct hin | simpl in len; lia].
  - intros [room two]. exists ([k], false).
    split; [apply good_single; lia|].
    rewrite press_pebble, (lift_single k two). discriminate.
Qed.

Theorem commit_acts_when_the_answer_fits :
  acts Commit <-> 1 <= sp /\ 1 <= N.
Proof.
  split.
  - intros ([c r] & (_ & pos & len) & moved). rewrite press_commit in moved.
    destruct (commit_cases (c, r)) as [(hin & _)|(_ & e)]; [|contradiction].
    simpl in hin. split; [|exact (pos N hin)].
    destruct c as [|y c]; [destruct hin | simpl in len; lia].
  - intros [room pos]. exists ([N], false).
    split; [apply good_single; assumption|].
    rewrite press_commit, (commit_in N [N] false); [discriminate|].
    left. reflexivity.
Qed.

(** Where the card says 1 and the table says 0. *)
Theorem the_card_charges_an_idle_lift k : k < 2 ->
  card (Pebble (Merge k)) = 1 /\ forall s, press s (Pebble (Merge k)) = s.
Proof.
  intro low. split; [reflexivity|]. intros [c r].
  rewrite press_pebble, lift_eq.
  destruct (can_wipe k c) eqn:e; [|reflexivity].
  apply can_wipe_spec in e. lia.
Qed.

End Price.

Print Assumptions a_free_move_merges_no_good_boards.
Print Assumptions off_the_good_boards_a_free_move_merges.
Print Assumptions good_boards_stay_good.
Print Assumptions a_paid_lift_merges.
Print Assumptions a_paid_lift_merges_only_pairs.
Print Assumptions a_paid_lift_sends_no_three_to_one.
Print Assumptions the_card_price_is_the_table_price.
Print Assumptions the_table_prices_exactly_the_priced_moves_that_act.
Print Assumptions a_lift_acts_from_square_two.
Print Assumptions commit_acts_when_the_answer_fits.
Print Assumptions the_card_charges_an_idle_lift.
