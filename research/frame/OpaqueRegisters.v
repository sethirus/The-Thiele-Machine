(** Registers that hold the values of a chain whole.

    A chain is x0, f(x0), f(f(x0)) and so on.  The value at index k is f
    applied k times to x0.  The input x0 has index 0.  It is always at
    hand and is never stored.

    A register is a number.  The number 0 is a blank register.  A number
    k from 1 up is a register that holds the value at index k.  The
    machine never looks inside a value.  It has six moves.

      Step s j     the source s is the input or a register that holds a
                   value.  Register j is blank.  Register j takes the
                   value one step after the source.  Free.
      Unstep s j   register j holds the value one step after the source.
                   Register j becomes blank.  Free.
      Copy i j     register i holds a value and register j is blank.
                   Register j takes the same value.  Free.
      Uncopy i j   registers i and j are different and hold the same
                   value.  Register j becomes blank.  Free.
      Swap i j     the two registers trade what they hold.  Free.
      Wipe j       register j becomes blank whatever it holds.  Costs 1.

    A move whose condition fails changes nothing.
    The bill of a program counts every Wipe written in it, including a
    Wipe that finds its register blank.

    The board of a register state is the list of indices held in some
    register, in rising order with no index listed twice.  This file
    shows that the board of a register program moves as the pennies of
    the strip game in ch22_toll.v move, and takes the penny wall from
    that file.  It is a reduction to the penny game and nothing more.

      the_board_is_good    the board of sp registers is a good board of
                           the strip game with sp slots.
      a_free_move_is_at_most_one_free_penny_move
                           a free register move leaves the board alone,
                           or places one penny next to a held one, or
                           lifts one penny next to a held one.
      a_wipe_is_at_most_one_penny_move
                           a wipe leaves the board alone, or lifts one
                           penny for free, or is one paid lift.
      a_program_is_a_penny_play
                           a register program is a penny play whose paid
                           lifts number at most the wipes, and every
                           board the program meets is met by the play.
      opaque_registers_stay_under_the_penny_wall
                           sp registers, from 2 up, with at most M wipes
                           hold no index above 2^sp - 1 + M 2^(sp-2).
      no_moment_of_a_program_passes_the_wall
                           the same at every moment of the program.
      one_opaque_register_holds_only_the_first_value
                           one register holds index 1 or nothing.
      a_penny_play_is_a_program
                           a penny play is a register program of the
                           same length, with one wipe for each paid
                           lift.
      opaque_registers_reach_the_penny_wall
                           a program with exactly M wipes holds the
                           index 2^sp - 1 + M 2^(sp-2). *)

From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
Require Import ch22_toll.
Import ListNotations.

(** Registers. *)

Definition get (j : nat) (rs : list nat) : nat := nth j rs 0.

Fixpoint put (j v : nat) (rs : list nat) {struct rs} : list nat :=
  match rs, j with
  | [], _ => []
  | _ :: r, 0 => v :: r
  | x :: r, S i => x :: put i v r
  end.

Inductive source : Type :=
| Input
| Held (i : nat).

Definition ready (s : source) (rs : list nat) : bool :=
  match s with Input => true | Held i => negb (get i rs =? 0) end.

Definition index (s : source) (rs : list nat) : nat :=
  match s with Input => 0 | Held i => get i rs end.

Inductive rmove : Type :=
| Step (s : source) (j : nat)
| Unstep (s : source) (j : nat)
| Copy (i j : nat)
| Uncopy (i j : nat)
| Swap (i j : nat)
| Wipe (j : nat).

Definition press (rs : list nat) (m : rmove) : list nat :=
  match m with
  | Step s j =>
      if ready s rs && (get j rs =? 0) then put j (S (index s rs)) rs else rs
  | Unstep s j =>
      if ready s rs && (get j rs =? S (index s rs)) then put j 0 rs else rs
  | Copy i j =>
      if negb (get i rs =? 0) && (get j rs =? 0) then put j (get i rs) rs else rs
  | Uncopy i j =>
      if negb (i =? j) && negb (get j rs =? 0) && (get i rs =? get j rs)
      then put j 0 rs else rs
  | Swap i j =>
      if (i <? length rs) && (j <? length rs)
      then put i (get j rs) (put j (get i rs) rs) else rs
  | Wipe j => put j 0 rs
  end.

Definition price (m : rmove) : nat :=
  match m with Wipe _ => 1 | _ => 0 end.

Definition run (rs : list nat) (ms : list rmove) : list nat := fold_left press ms rs.

Fixpoint bill (ms : list rmove) : nat :=
  match ms with [] => 0 | m :: r => price m + bill r end.

Definition blank (sp : nat) : list nat := repeat 0 sp.

(** The board of a register state. *)

Fixpoint board (rs : list nat) : list nat :=
  match rs with
  | [] => []
  | 0 :: r => board r
  | v :: r => ins v (board r)
  end.

Lemma length_put j v rs : length (put j v rs) = length rs.
Proof.
  revert j. induction rs as [|x r IH]; intro j; [reflexivity|].
  destruct j as [|j]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma put_beyond j v rs : length rs <= j -> put j v rs = rs.
Proof.
  revert j. induction rs as [|x r IH]; intros j far; [reflexivity|].
  destruct j as [|j]; simpl in *; [lia | rewrite IH by lia; reflexivity].
Qed.

Lemma get_put i j v rs :
  get i (put j v rs) = if (i =? j) && (j <? length rs) then v else get i rs.
Proof.
  unfold get. revert i j. induction rs as [|x r IH]; intros i j.
  - simpl. rewrite andb_false_r. reflexivity.
  - destruct j as [|j]; destruct i as [|i]; try reflexivity. apply IH.
Qed.

Lemma get_put_same j v rs : j < length rs -> get j (put j v rs) = v.
Proof.
  intro inside. rewrite get_put, Nat.eqb_refl.
  apply Nat.ltb_lt in inside. rewrite inside. reflexivity.
Qed.

Lemma get_put_other i j v rs : i <> j -> get i (put j v rs) = get i rs.
Proof.
  intro ne. rewrite get_put. apply Nat.eqb_neq in ne. rewrite ne. reflexivity.
Qed.

Lemma get_beyond j rs : length rs <= j -> get j rs = 0.
Proof. intro far. apply nth_overflow. exact far. Qed.

Lemma in_board x rs : In x (board rs) <-> 1 <= x /\ exists i, get i rs = x.
Proof.
  induction rs as [|v r IH].
  - simpl. split; [tauto|]. intros (pos & i & e).
    unfold get in e. destruct i; simpl in e; lia.
  - destruct v as [|v].
    + change (board (0 :: r)) with (board r). rewrite IH.
      split; intros (pos & i & e); (split; [exact pos|]).
      * exists (S i). exact e.
      * destruct i as [|i]; [unfold get in e; simpl in e; lia|].
        exists i. exact e.
    + change (board (S v :: r)) with (ins (S v) (board r)). rewrite in_ins, IH.
      split.
      * intros [->|(pos & i & e)].
        -- split; [lia | exists 0; reflexivity].
        -- split; [exact pos | exists (S i); exact e].
      * intros (pos & i & e). destruct i as [|i].
        -- left. symmetry. exact e.
        -- right. split; [exact pos | exists i; exact e].
Qed.

Lemma held_on_board j rs : get j rs <> 0 -> In (get j rs) (board rs).
Proof. intro some. apply in_board. split; [lia | exists j; reflexivity]. Qed.

Lemma board_sorted rs : StronglySorted lt (board rs).
Proof.
  induction rs as [|v r IH]; [constructor|].
  destruct v as [|v]; [exact IH | apply sorted_ins; exact IH].
Qed.

Lemma length_ins_le k c : length (ins k c) <= S (length c).
Proof.
  induction c as [|y r IH]; simpl; [lia|].
  destruct (k <? y); simpl; [lia|]. destruct (k =? y); simpl; lia.
Qed.

Lemma board_fits rs : length (board rs) <= length rs.
Proof.
  induction rs as [|v r IH]; [simpl; lia|].
  destruct v as [|v]; simpl; [lia|].
  pose proof (length_ins_le (S v) (board r)). lia.
Qed.

(** A blank register leaves a slot free on the board. *)
Lemma board_room j rs : j < length rs -> get j rs = 0 ->
  length (board rs) < length rs.
Proof.
  revert j. induction rs as [|v r IH]; intros j inside empty; [simpl in inside; lia|].
  destruct j as [|j].
  - unfold get in empty. simpl in empty. subst v. simpl.
    pose proof (board_fits r). lia.
  - assert (less : length (board r) < length r).
    { apply (IH j); [simpl in inside; lia | exact empty]. }
    destruct v as [|v]; simpl; [lia|].
    pose proof (length_ins_le (S v) (board r)). lia.
Qed.

Theorem the_board_is_good rs : good (length rs) (board rs).
Proof.
  split; [apply board_sorted|]. split; [|apply board_fits].
  intros x hin. apply in_board in hin. tauto.
Qed.

Lemma ins_held k c : StronglySorted lt c -> In k c -> ins k c = c.
Proof.
  intros srt hin. apply sorted_ext; [apply sorted_ins; exact srt | exact srt|].
  intro x. rewrite in_ins. split; [intros [->|h]; assumption | tauto].
Qed.

(** How the board moves when one register is written. *)

Lemma board_filled j v rs : j < length rs -> get j rs = 0 -> 1 <= v ->
  board (put j v rs) = ins v (board rs).
Proof.
  intros inside empty pos.
  apply sorted_ext; [apply board_sorted | apply sorted_ins, board_sorted|].
  intro x. rewrite in_ins, !in_board. split.
  - intros (px & i & e). rewrite get_put in e.
    destruct ((i =? j) && (j <? length rs)).
    + left. symmetry. exact e.
    + right. split; [exact px | exists i; exact e].
  - intros [->|(px & i & e)]; (split; [assumption|]).
    + exists j. apply get_put_same. exact inside.
    + exists i. rewrite get_put_other; [exact e|].
      intro same. subst i. lia.
Qed.

Lemma board_filled_with_a_held_value j v rs : get j rs = 0 -> In v (board rs) ->
  board (put j v rs) = board rs.
Proof.
  intros empty hin. destruct (Nat.lt_ge_cases j (length rs)) as [inside|far].
  - rewrite (board_filled j v rs inside empty).
    + apply ins_held; [apply board_sorted | exact hin].
    + apply in_board in hin. tauto.
  - rewrite (put_beyond j v rs far). reflexivity.
Qed.

Lemma board_blanked j rs :
  (In (get j rs) (board (put j 0 rs)) /\ board (put j 0 rs) = board rs) \/
  (~ In (get j rs) (board (put j 0 rs)) /\
   board (put j 0 rs) = del (get j rs) (board rs)).
Proof.
  destruct (in_dec Nat.eq_dec (get j rs) (board (put j 0 rs))) as [still|gone].
  - left. split; [exact still|].
    apply sorted_ext; try apply board_sorted.
    intro x. rewrite !in_board. split; intros (px & i & e).
    + split; [exact px|]. rewrite get_put in e.
      destruct ((i =? j) && (j <? length rs)); [lia | exists i; exact e].
    + destruct (Nat.eq_dec i j) as [->|ne].
      * rewrite <- e. apply in_board. exact still.
      * split; [exact px|]. exists i. rewrite get_put_other; assumption.
  - right. split; [exact gone|].
    apply sorted_ext; [apply board_sorted | apply sorted_del, board_sorted|].
    intro x. rewrite in_del. split.
    + intro hin. split.
      * apply in_board in hin. destruct hin as (px & i & e).
        apply in_board. split; [exact px|]. rewrite get_put in e.
        destruct ((i =? j) && (j <? length rs)); [lia | exists i; exact e].
      * intro same. subst x. exact (gone hin).
    + intros (hin & ne). apply in_board in hin. destruct hin as (px & i & e).
      apply in_board. split; [exact px|]. exists i.
      rewrite get_put_other; [exact e|]. intro same. subst i. exact (ne (eq_sym e)).
Qed.

Lemma board_swapped i j rs : i < length rs -> j < length rs ->
  board (put i (get j rs) (put j (get i rs) rs)) = board rs.
Proof.
  intros ii jj.
  assert (g : forall t, get t (put i (get j rs) (put j (get i rs) rs)) =
            if t =? i then get j rs else if t =? j then get i rs else get t rs).
  { intro t. rewrite !get_put, length_put.
    rewrite (proj2 (Nat.ltb_lt _ _) ii), (proj2 (Nat.ltb_lt _ _) jj), !andb_true_r.
    reflexivity. }
  apply sorted_ext; try apply board_sorted.
  intro x. rewrite !in_board.
  split; intros (px & t & e); (split; [exact px|]).
  - rewrite g in e. destruct (t =? i); [exists j; exact e|].
    destruct (t =? j); [exists i; exact e | exists t; exact e].
  - destruct (Nat.eq_dec t i) as [->|ni].
    + exists j. rewrite g. destruct (Nat.eqb_spec j i) as [->|nj]; [exact e|].
      rewrite Nat.eqb_refl. exact e.
    + destruct (Nat.eq_dec t j) as [->|nj].
      * exists i. rewrite g, Nat.eqb_refl. exact e.
      * exists t. rewrite g.
        rewrite (proj2 (Nat.eqb_neq _ _) ni), (proj2 (Nat.eqb_neq _ _) nj). exact e.
Qed.

(** One register move against one penny move. *)

Lemma filling_places j v rs : get j rs = 0 -> 1 <= v ->
  (v = 1 \/ In (v - 1) (board rs)) ->
  board (put j v rs) = board rs \/
  mstep (length rs) (board rs) (Place v) (board (put j v rs)) 0.
Proof.
  intros empty pos left.
  destruct (Nat.lt_ge_cases j (length rs)) as [inside|far];
    [|left; rewrite (put_beyond j v rs far); reflexivity].
  rewrite (board_filled j v rs inside empty pos).
  destruct (in_dec Nat.eq_dec v (board rs)) as [here|fresh].
  - left. apply ins_held; [apply board_sorted | exact here].
  - right. apply mstep_place; [exact pos | exact fresh | exact left|].
    exact (board_room j rs inside empty).
Qed.

Lemma blanking_lifts j rs :
  (get j rs = 1 \/ In (get j rs - 1) (board rs)) ->
  board (put j 0 rs) = board rs \/
  mstep (length rs) (board rs) (Unplace (get j rs)) (board (put j 0 rs)) 0.
Proof.
  intro left.
  assert (some : get j rs <> 0).
  { destruct left as [one|hin]; [lia|]. apply in_board in hin. lia. }
  destruct (board_blanked j rs) as [(_ & same)|(_ & less)]; [left; exact same|].
  right. rewrite less. apply mstep_unplace; [|exact left].
  apply held_on_board. exact some.
Qed.

Lemma source_is_left s rs : ready s rs = true ->
  S (index s rs) = 1 \/ In (S (index s rs) - 1) (board rs).
Proof.
  destruct s as [|i]; simpl; intro rdy; [left; reflexivity|].
  right. rewrite Nat.sub_0_r. apply held_on_board.
  apply negb_true_iff, Nat.eqb_neq in rdy. exact rdy.
Qed.

Theorem a_free_move_is_at_most_one_free_penny_move rs m : price m = 0 ->
  board (press rs m) = board rs \/
  exists k, mstep (length rs) (board rs) (Place k) (board (press rs m)) 0 \/
            mstep (length rs) (board rs) (Unplace k) (board (press rs m)) 0.
Proof.
  destruct m as [s j|s j|i j|i j|i j|j]; simpl; intro free; try discriminate free.
  - destruct (ready s rs && (get j rs =? 0)) eqn:ok; [|left; reflexivity].
    apply andb_true_iff in ok. destruct ok as (rdy & empty).
    apply Nat.eqb_eq in empty.
    destruct (filling_places j (S (index s rs)) rs empty (le_n_S _ _ (Nat.le_0_l _))
                (source_is_left s rs rdy)) as [same|placed].
    + left. exact same.
    + right. exists (S (index s rs)). left. exact placed.
  - destruct (ready s rs && (get j rs =? S (index s rs))) eqn:ok; [|left; reflexivity].
    apply andb_true_iff in ok. destruct ok as (rdy & next).
    apply Nat.eqb_eq in next.
    assert (left : get j rs = 1 \/ In (get j rs - 1) (board rs)).
    { rewrite next. exact (source_is_left s rs rdy). }
    destruct (blanking_lifts j rs left) as [same|lifted].
    + left. exact same.
    + right. exists (get j rs). right. exact lifted.
  - destruct (negb (get i rs =? 0) && (get j rs =? 0)) eqn:ok; [|left; reflexivity].
    apply andb_true_iff in ok. destruct ok as (some & empty).
    apply negb_true_iff, Nat.eqb_neq in some. apply Nat.eqb_eq in empty.
    left. apply board_filled_with_a_held_value; [exact empty|].
    apply held_on_board. exact some.
  - destruct (negb (i =? j) && negb (get j rs =? 0) && (get i rs =? get j rs)) eqn:ok;
      [|left; reflexivity].
    apply andb_true_iff in ok. destruct ok as (ok & twin).
    apply andb_true_iff in ok. destruct ok as (apart & some).
    apply negb_true_iff, Nat.eqb_neq in apart. apply negb_true_iff, Nat.eqb_neq in some.
    apply Nat.eqb_eq in twin.
    destruct (board_blanked j rs) as [(_ & same)|(gone & _)]; [left; exact same|].
    exfalso. apply gone. apply in_board. split; [lia|].
    exists i. rewrite get_put_other; assumption.
  - destruct ((i <? length rs) && (j <? length rs)) eqn:ok; [|left; reflexivity].
    apply andb_true_iff in ok. destruct ok as (ii & jj).
    apply Nat.ltb_lt in ii. apply Nat.ltb_lt in jj.
    left. apply board_swapped; assumption.
Qed.

Theorem a_wipe_is_at_most_one_penny_move rs j :
  board (press rs (Wipe j)) = board rs \/
  mstep (length rs) (board rs) (Unplace (get j rs)) (board (press rs (Wipe j))) 0 \/
  mstep (length rs) (board rs) (Merge (get j rs)) (board (press rs (Wipe j))) 1.
Proof.
  simpl. destruct (board_blanked j rs) as [(_ & same)|(_ & less)]; [left; exact same|].
  destruct (Nat.eq_dec (get j rs) 0) as [none|some].
  - left. rewrite less, none. apply del_notin.
    intro hin. apply in_board in hin. lia.
  - right. rewrite less. pose proof (held_on_board j rs some) as here.
    destruct (Nat.eq_dec (get j rs) 1) as [one|more].
    + left. apply mstep_unplace; [exact here | left; exact one].
    + destruct (in_dec Nat.eq_dec (get j rs - 1) (board rs)) as [held|bare].
      * left. apply mstep_unplace; [exact here | right; exact held].
      * right. apply mstep_merge; [exact here | lia | exact bare].
Qed.

Lemma a_move_is_at_most_one_penny_move rs m :
  board (press rs m) = board rs \/
  exists pm w, mstep (length rs) (board rs) pm (board (press rs m)) w /\ w <= price m.
Proof.
  destruct (price m) eqn:cost.
  - destruct (a_free_move_is_at_most_one_free_penny_move rs m cost)
      as [same|(k & [placed|lifted])]; [left; exact same| |].
    + right. exists (Place k), 0. split; [exact placed | lia].
    + right. exists (Unplace k), 0. split; [exact lifted | lia].
  - destruct m as [s j|s j|i j|i j|i j|j]; try discriminate cost.
    injection cost as <-.
    destruct (a_wipe_is_at_most_one_penny_move rs j) as [same|[lifted|paid]];
      [left; exact same| |].
    + right. exists (Unplace (get j rs)), 0. split; [exact lifted | lia].
    + right. exists (Merge (get j rs)), 1. split; [exact paid | lia].
Qed.

Lemma length_press rs m : length (press rs m) = length rs.
Proof.
  destruct m as [s j|s j|i j|i j|i j|j]; simpl;
    try match goal with |- context [if ?b then _ else _] => destruct b end;
    rewrite ?length_put; reflexivity.
Qed.

Lemma length_run ms : forall rs, length (run rs ms) = length rs.
Proof.
  induction ms as [|m ms IH]; intro rs; [reflexivity|].
  simpl. rewrite IH. apply length_press.
Qed.

Lemma bill_app a b : bill (a ++ b) = bill a + bill b.
Proof. induction a as [|m a IH]; simpl; [reflexivity | rewrite IH; lia]. Qed.

(** A register program against a penny play. *)

Theorem a_program_is_a_penny_play ms : forall rs, exists pms B,
  play (length rs) (board rs) pms B (board (run rs ms)) /\ B <= bill ms /\
  forall pre post, ms = pre ++ post ->
    In (board (run rs pre)) (board rs :: trace (board rs) pms).
Proof.
  induction ms as [|m ms IH]; intro rs.
  - exists [], 0. split; [constructor|]. split; [simpl; lia|].
    intros pre post cut. symmetry in cut. apply app_eq_nil in cut.
    destruct cut as [-> _]. left. reflexivity.
  - destruct (IH (press rs m)) as (pms & B & pl & le & met).
    rewrite length_press in pl.
    change (run rs (m :: ms)) with (run (press rs m) ms).
    change (bill (m :: ms)) with (price m + bill ms).
    destruct (a_move_is_at_most_one_penny_move rs m) as [same|(pm & w & hm & cheap)].
    + rewrite same in pl, met. exists pms, B.
      split; [exact pl|]. split; [lia|].
      intros pre post cut. destruct pre as [|m0 pre]; [left; reflexivity|].
      injection cut as <- cut.
      change (run rs (m :: pre)) with (run (press rs m) pre).
      exact (met pre post cut).
    + exists (pm :: pms), (w + B).
      split; [econstructor; eassumption|]. split; [lia|].
      intros pre post cut. destruct pre as [|m0 pre]; [left; reflexivity|].
      injection cut as <- cut. right.
      change (run rs (m :: pre)) with (run (press rs m) pre).
      change (trace (board rs) (pm :: pms))
        with (exec pm (board rs) :: trace (exec pm (board rs)) pms).
      rewrite <- (mstep_exec _ _ _ _ _ hm).
      exact (met pre post cut).
Qed.

Lemma board_blank sp : board (blank sp) = [].
Proof. induction sp as [|sp IH]; [reflexivity | exact IH]. Qed.

Lemma length_blank sp : length (blank sp) = sp.
Proof. apply repeat_length. Qed.

Lemma a_held_index_is_reached sp ms j : get j (run (blank sp) ms) <> 0 ->
  exists B, B <= bill ms /\ reaches sp B (get j (run (blank sp) ms)).
Proof.
  intro some.
  destruct (a_program_is_a_penny_play ms (blank sp)) as (pms & B & pl & le & _).
  rewrite length_blank, board_blank in pl.
  exists B. split; [exact le|].
  exists (board (run (blank sp) ms)).
  split; [exact (play_reach _ _ _ _ _ pl) | apply held_on_board; exact some].
Qed.

(** The wall. *)

Theorem opaque_registers_stay_under_the_penny_wall sp M ms j :
  2 <= sp -> bill ms <= M ->
  get j (run (blank sp) ms) <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intros room budget.
  destruct (Nat.eq_dec (get j (run (blank sp) ms)) 0) as [none|some]; [lia|].
  destruct (a_held_index_is_reached sp ms j some) as (B & le & got).
  apply (space_merge_wall_within_budget sp M B _ room); [lia | exact got].
Qed.

Theorem no_moment_of_a_program_passes_the_wall sp M pre post j :
  2 <= sp -> bill (pre ++ post) <= M ->
  get j (run (blank sp) pre) <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intros room budget. rewrite bill_app in budget.
  apply opaque_registers_stay_under_the_penny_wall; [exact room | lia].
Qed.

Theorem one_opaque_register_holds_only_the_first_value ms j :
  get j (run (blank 1) ms) <= 1.
Proof.
  destruct (Nat.eq_dec (get j (run (blank 1) ms)) 0) as [none|some]; [lia|].
  destruct (a_held_index_is_reached 1 ms j some) as (B & _ & got).
  destruct (one_pebble_reaches_one_square _ _ got) as [one _]. lia.
Qed.

(** Attainment.  A register state is tidy when no two registers hold the
    same value. *)

Fixpoint tidy (rs : list nat) : Prop :=
  match rs with
  | [] => True
  | v :: r => (v = 0 \/ ~ In v r) /\ tidy r
  end.

Lemma tidy_blank sp : tidy (blank sp).
Proof. induction sp as [|sp IH]; simpl; [exact I | split; [left; reflexivity | exact IH]]. Qed.

Lemma get_in j rs : get j rs <> 0 -> In (get j rs) rs.
Proof.
  intro some. destruct (Nat.lt_ge_cases j (length rs)) as [inside|far].
  - apply nth_In. exact inside.
  - exfalso. apply some. apply get_beyond. exact far.
Qed.

Lemma tidy_apart rs : tidy rs -> forall i j,
  get i rs = get j rs -> get i rs <> 0 -> i = j.
Proof.
  induction rs as [|v r IH]; intros clean i j same some.
  - exfalso. apply some. apply get_beyond. simpl. lia.
  - destruct clean as (lone & clean). destruct i as [|i]; destruct j as [|j].
    + reflexivity.
    + exfalso. change (v = get j r) in same. change (v <> 0) in some.
      destruct lone as [none|absent]; [exact (some none)|].
      apply absent. rewrite same. apply get_in. rewrite <- same. exact some.
    + exfalso. change (get i r = v) in same. change (get i r <> 0) in some.
      destruct lone as [none|absent]; [lia|].
      apply absent. rewrite <- same. apply get_in. exact some.
    + f_equal. apply (IH clean); assumption.
Qed.

Lemma in_put x j v rs : In x (put j v rs) -> x = v \/ In x rs.
Proof.
  revert j. induction rs as [|y r IH]; intros j hin; [destruct hin|].
  destruct j as [|j]; simpl in hin.
  - destruct hin as [<-|hin]; [left; reflexivity | right; right; exact hin].
  - destruct hin as [<-|hin]; [right; left; reflexivity|].
    destruct (IH j hin) as [e|h]; [left; exact e | right; right; exact h].
Qed.

Lemma tidy_put j v rs : tidy rs -> (v = 0 \/ ~ In v rs) -> tidy (put j v rs).
Proof.
  revert j. induction rs as [|y r IH]; intros j clean fresh; [exact I|].
  destruct clean as (lone & clean). destruct j as [|j]; simpl.
  - split; [|exact clean].
    destruct fresh as [none|absent]; [left; exact none|].
    right. intro hin. apply absent. right. exact hin.
  - split.
    + destruct lone as [none|alone]; [left; exact none|].
      destruct (Nat.eq_dec y 0) as [none|some]; [left; exact none|].
      right. intro hin. destruct (in_put y j v r hin) as [same|old]; [|exact (alone old)].
      destruct fresh as [none|absent]; [lia|].
      apply absent. left. exact same.
    + apply IH; [exact clean|].
      destruct fresh as [none|absent]; [left; exact none|].
      right. intro hin. apply absent. right. exact hin.
Qed.

Lemma tidy_room rs : tidy rs -> length (board rs) < length rs ->
  exists j, j < length rs /\ get j rs = 0.
Proof.
  induction rs as [|v r IH]; intros clean less; [simpl in less; lia|].
  destruct clean as (lone & clean). destruct v as [|v].
  - exists 0. split; [simpl; lia | reflexivity].
  - destruct lone as [none|alone]; [discriminate none|].
    assert (fresh : ~ In (S v) (board r)).
    { intro hin. apply in_board in hin. destruct hin as (_ & i & e).
      apply alone. rewrite <- e. apply get_in. rewrite e. discriminate. }
    change (board (S v :: r)) with (ins (S v) (board r)) in less.
    rewrite (length_ins _ _ fresh) in less.
    destruct (IH clean) as (j & inside & empty); [simpl in less; lia|].
    exists (S j). split; [simpl; lia | exact empty].
Qed.

Lemma tidy_blanked j rs : tidy rs -> get j rs <> 0 ->
  board (put j 0 rs) = del (get j rs) (board rs).
Proof.
  intros clean some.
  destruct (board_blanked j rs) as [(still & _)|(_ & less)]; [|exact less].
  exfalso. apply in_board in still. destruct still as (_ & i & e).
  rewrite get_put in e. destruct (Nat.eq_dec i j) as [same|ne].
  - subst i. rewrite Nat.eqb_refl in e.
    destruct (j <? length rs) eqn:inside; simpl in e; [lia|].
    apply Nat.ltb_ge in inside. apply some. apply get_beyond. exact inside.
  - rewrite (proj2 (Nat.eqb_neq i j) ne) in e. simpl in e.
    apply ne. apply (tidy_apart rs clean i j e). rewrite e. exact some.
Qed.

Lemma a_source_for k rs : 1 <= k -> (k = 1 \/ In (k - 1) (board rs)) ->
  exists s, ready s rs = true /\ S (index s rs) = k.
Proof.
  intros pos [one|hin].
  - exists Input. split; [reflexivity | simpl; lia].
  - apply in_board in hin. destruct hin as (px & i & e).
    exists (Held i). simpl. rewrite e. split; [|lia].
    apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

Lemma a_penny_move_is_a_register_move rs pm c1 w : tidy rs ->
  mstep (length rs) (board rs) pm c1 w ->
  exists m, price m = w /\ tidy (press rs m) /\ board (press rs m) = c1.
Proof.
  intros clean hm. inversion hm as [c k pos fresh left room|c k here left|c k here two bare]; subst.
  - destruct (tidy_room rs clean room) as (j & inside & empty).
    destruct (a_source_for k rs pos left) as (s & rdy & next).
    exists (Step s j). split; [reflexivity|].
    simpl. rewrite rdy, empty, next. simpl. split.
    + apply tidy_put; [exact clean|]. right. intro hin.
      apply fresh. apply in_board. split; [exact pos|].
      destruct (In_nth rs k 0 hin) as (i & _ & e). exists i. exact e.
    + apply board_filled; assumption.
  - apply in_board in here. destruct here as (pos & j & e).
    destruct (a_source_for k rs pos left) as (s & rdy & next).
    exists (Unstep s j). split; [reflexivity|].
    simpl. rewrite rdy, next, e, Nat.eqb_refl. simpl. split.
    + apply tidy_put; [exact clean | left; reflexivity].
    + rewrite <- e. apply tidy_blanked; [exact clean | lia].
  - apply in_board in here. destruct here as (pos & j & e).
    exists (Wipe j). split; [reflexivity|]. simpl. split.
    + apply tidy_put; [exact clean | left; reflexivity].
    + rewrite <- e. apply tidy_blanked; [exact clean | lia].
Qed.

Theorem a_penny_play_is_a_program sp c pms M c' : play sp c pms M c' ->
  forall rs, tidy rs -> length rs = sp -> board rs = c ->
  exists ms, length ms = length pms /\ bill ms = M /\
             tidy (run rs ms) /\ board (run rs ms) = c'.
Proof.
  intro pl. induction pl as [c|c pm c1 w pms M c2 hm _ IH]; intros rs clean size at_c.
  - exists []. repeat split; [exact clean | exact at_c].
  - subst sp c.
    destruct (a_penny_move_is_a_register_move rs pm c1 w clean hm)
      as (m & cost & clean1 & at_c1).
    destruct (IH (press rs m) clean1 (length_press rs m) at_c1)
      as (ms & same & total & clean2 & at_c2).
    exists (m :: ms). split; [simpl; rewrite same; reflexivity|].
    split; [simpl; rewrite cost, total; reflexivity|].
    split; [exact clean2 | exact at_c2].
Qed.

Theorem opaque_registers_reach_the_penny_wall sp M : 2 <= sp ->
  exists ms j, bill ms = M /\
    get j (run (blank sp) ms) = 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intro room.
  destruct (space_merge_lower_bound sp M room) as (c & far & here).
  destruct (reach_play _ _ _ _ far) as [pms pl].
  destruct (a_penny_play_is_a_program sp [] pms M c pl (blank sp)
              (tidy_blank sp) (length_blank sp) (board_blank sp))
    as (ms & _ & total & _ & at_c).
  rewrite <- at_c in here. apply in_board in here. destruct here as (_ & j & e).
  exists ms, j. split; [exact total | exact e].
Qed.

Print Assumptions the_board_is_good.
Print Assumptions a_free_move_is_at_most_one_free_penny_move.
Print Assumptions a_wipe_is_at_most_one_penny_move.
Print Assumptions a_program_is_a_penny_play.
Print Assumptions opaque_registers_stay_under_the_penny_wall.
Print Assumptions no_moment_of_a_program_passes_the_wall.
Print Assumptions one_opaque_register_holds_only_the_first_value.
Print Assumptions a_penny_play_is_a_program.
Print Assumptions opaque_registers_reach_the_penny_wall.
