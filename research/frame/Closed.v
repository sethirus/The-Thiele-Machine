(** The closed world comes first.

    A world is closed and lossless when no move sends two of its states
    to one.  This file proves that such a world, if finite, settles
    nothing: a reading that stays never rises.  A machine that settles
    something is therefore a part of a larger world, and the rest of
    that world must take what the machine forgets.  If the rest is
    finite and loses nothing anywhere, the part cannot merge at all.  If
    the rest starts blank, each move of the part needs at least as many
    outside states as the most states it sends to one, fresh room of
    exactly that size is enough, and a move that raises the reading
    needs at least two.  With an endless outside every finite machine is
    part of a lossless world.

    So the price on a Thiele machine is the least opening its table
    allows.  Nobody writes it on the card.  The definition of Chapter 0
    is what an open part of a lossless world looks like from inside. *)

From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import Forced.
Import ListNotations.

Lemma map_apart {U V : Type} (g : U -> V) (l : list U) :
  NoDup l -> (forall a b, In a l -> In b l -> g a = g b -> a = b) ->
  NoDup (map g l).
Proof.
  induction 1 as [|x l notin nodup IH]; intros apart; simpl; constructor.
  - intros inmap. apply in_map_iff in inmap. destruct inmap as [z [same inz]].
    apply notin. rewrite <- (apart z x); [exact inz | now right | now left | exact same].
  - apply IH. intros a b ina inb. apply apart; now right.
Qed.

Lemma nodup_join {U : Type} (l l' : list U) :
  NoDup l -> NoDup l' -> (forall x, In x l -> In x l' -> False) -> NoDup (l ++ l').
Proof.
  induction 1 as [|x l notin nodup IH]; intros clean' apart; simpl; [exact clean'|].
  constructor.
  - intros inapp. apply in_app_or in inapp. destruct inapp as [inl|inl'];
      [contradiction | exact (apart x (or_introl eq_refl) inl')].
  - apply IH; [exact clean'|]. intros y iny. apply apart. now right.
Qed.

Section World.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable starts : ax_state A P X -> Prop.

Notation St := (ax_state A P X).
Notation I := (ax_instr A P X).
Notation step := (ax_step A P X).
Notation read := (ax_rec A P X).

Definition lossless : Prop := forall i, ax_step_injective X i.

Lemma bp_le_dec (x y : A) : {bp_le P x y} + {~ bp_le P x y}.
Proof. unfold bp_le. destruct (bp_leb A P x y); [left; reflexivity | right; discriminate]. Defined.

Variable all : list St.
Hypothesis finite : ax_finite X all.

(** A closed, finite, lossless world whose reading stays never raises it. *)
Theorem a_closed_world_settles_nothing :
  ax_grows (X:=X) -> lossless -> ~ ax_distinction X starts.
Proof.
  intros grows apart [s [tr [_ up]]]. apply up. clear up.
  revert s. induction tr as [|i tr IH]; intros s; simpl; [apply bp_le_refl|].
  eapply bp_le_trans; [apply IH|].
  destruct (bp_le_dec (read (step s i)) (read s)) as [back|out]; [exact back|].
  exfalso. exact (ax_growth_exit_merges all s i finite grows out (apart i)).
Qed.

Variable eq_dec : forall a b : St, {a = b} + {a <> b}.

(** A larger world.  The part's state sits beside an outside state from
    a set E.  The whole move h changes both.  The part sees only its own
    step. *)

Section Opened.

Variable E : Type.
Variable outs : list E.
Hypothesis every_out : forall e, In e outs.
Variable i : I.
Variable h : St * E -> St * E.
Hypothesis part_sees_itself : forall s e, fst (h (s, e)) = step s i.

(** If the outside is finite and the whole loses nothing anywhere, the
    part loses nothing either.  A finite closed whole has no room for a
    merge. *)
Theorem a_finite_lossless_whole_does_not_merge :
  NoDup outs -> (forall p q, h p = h q -> p = q) -> (exists e, In e outs) ->
  ax_step_injective X i.
Proof.
  intros clean whole [e0 in0] a b same.
  destruct (eq_dec a b) as [yes|no]; [exact yes|exfalso].
  set (la := map (fun e => h (a, e)) outs).
  set (lb := map (fun e => h (b, e)) outs).
  assert (nodup_one : forall x, NoDup (map (fun e => h (x, e)) outs)).
  { intros x. apply map_apart; [exact clean|].
    intros e e' _ _ he. apply whole in he. congruence. }
  assert (nodup : NoDup (la ++ lb)).
  { apply nodup_join; [apply nodup_one | apply nodup_one|].
    intros p inla inlb. unfold la, lb in *. apply in_map_iff in inla, inlb.
    destruct inla as [e [<- _]]. destruct inlb as [e' [he _]].
    apply whole in he. congruence. }
  assert (inside : incl (la ++ lb) (map (fun e => (step a i, e)) outs)).
  { intros p inp. apply in_app_or in inp.
    assert (forall x, step x i = step a i -> forall e, In (h (x, e)) (map (fun e => (step a i, e)) outs)) as lands_on.
    { intros x sx e. apply in_map_iff. exists (snd (h (x, e))). split; [|apply every_out].
      rewrite <- sx, <- (part_sees_itself x e). destruct (h (x, e)); reflexivity. }
    destruct inp as [inp|inp]; unfold la, lb in inp; apply in_map_iff in inp;
      destruct inp as [e [<- _]]; apply lands_on; [reflexivity | symmetry; exact same]. }
  pose proof (NoDup_incl_length nodup inside) as len.
  rewrite app_length in len. unfold la, lb in len. rewrite !map_length in len.
  destruct outs as [|e1 rest]; [contradiction | simpl in len; lia].
Qed.

Variable e0 : E.

(** Fresh room.  The outside starts blank, at e0, and the whole loses
    nothing from the states it is used from.  Then the outside has at
    least as many states as the most states the part's move sends to
    one. *)
Theorem blank_room_covers_the_merge :
  (forall a b, h (a, e0) = h (b, e0) -> a = b) ->
  fan X all eq_dec i <= length outs.
Proof.
  intros fresh. unfold fan. apply max_below. intros y _.
  set (tag := fun s => snd (h (s, e0))).
  assert (nodup : NoDup (map tag (fiber A P X all eq_dec i y))).
  { apply map_apart; [apply (fiber_nodup A P X all finite eq_dec)|].
    intros a b ina inb same.
    apply (fiber_spec A P X all finite eq_dec) in ina.
    apply (fiber_spec A P X all finite eq_dec) in inb.
    apply fresh.
    pose proof (part_sees_itself a e0) as fa. pose proof (part_sees_itself b e0) as fb.
    unfold tag in same. destruct (h (a, e0)) as [ya ea]. destruct (h (b, e0)) as [yb eb].
    simpl in *. congruence. }
  assert (inside : incl (map tag (fiber A P X all eq_dec i y)) outs).
  { intros e _. apply every_out. }
  pose proof (NoDup_incl_length nodup inside) as len. rewrite map_length in len. exact len.
Qed.

(** A move that raises the reading needs at least two blank outside
    states. *)
Theorem a_rise_needs_two_blank_outside_states (s : St) :
  ax_grows (X:=X) -> ax_exits (X:=X) s i ->
  (forall a b, h (a, e0) = h (b, e0) -> a = b) -> 2 <= length outs.
Proof.
  intros grows up fresh.
  pose proof (a_rising_move_is_priced_by_the_table A P X all finite eq_dec s i grows up) as one.
  assert (two : 2 <= fan X all eq_dec i).
  { destruct (le_lt_dec (fan X all eq_dec i) 1) as [low|high]; [|lia].
    apply (free_exactly_when_one_ticket_covers A P X all finite eq_dec i) in low.
    unfold forced_cost in one, low. congruence. }
  pose proof (blank_room_covers_the_merge fresh). lia.
Qed.

End Opened.

(** Fresh room of exactly the merge's size is enough.  Write a ticket
    into a blank outside state at each press, and no two states of the
    part are lost. *)
Theorem fresh_room_is_enough (i : I) :
  exists g : St -> nat, (forall s, g s < fan X all eq_dec i) /\
    forall a b, (step a i, g a) = (step b i, g b) -> a = b.
Proof.
  destruct (proj2 (the_tickets_a_press_needs A P X all finite eq_dec i (fan X all eq_dec i))
              (le_n _)) as [g [small apart]].
  exists g. split; [exact small|]. intros a b same. injection same as same_y same_g.
  exact (apart a b same_y same_g).
Qed.

Lemma fan_positive (i : I) (s : St) : 1 <= fan X all eq_dec i.
Proof.
  assert (own : In s (fiber A P X all eq_dec i (step s i)))
    by (apply (fiber_spec A P X all finite eq_dec); reflexivity).
  pose proof (max_above A P X (fun y => length (fiber A P X all eq_dec i y)) all (step s i)
                (proj2 finite (step s i))) as top.
  assert (one : 1 <= length (fiber A P X all eq_dec i (step s i))).
  { destruct (fiber A P X all eq_dec i (step s i)); [contradiction | simpl; lia]. }
  unfold fan. eapply Nat.le_trans; [exact one | exact top].
Qed.

(** Every finite machine is a part of a lossless world.  The outside is
    an endless supply of numbers, and each press writes its ticket into
    it. *)
Theorem every_machine_is_part_of_a_lossless_world (i : I) (s0 : St) :
  exists h : St * nat -> St * nat,
    (forall p q, h p = h q -> p = q) /\ forall s n, fst (h (s, n)) = step s i.
Proof.
  destruct (fresh_room_is_enough i) as [g [small apart]].
  set (F := fan X all eq_dec i).
  assert (pos : 1 <= F) by exact (fan_positive i s0).
  exists (fun p => (step (fst p) i, snd p * F + g (fst p))). split; [|reflexivity].
  intros [a n] [b m] same. simpl in same. injection same as same_y same_n.
  pose proof (small a) as ga. pose proof (small b) as gb. fold F in ga, gb.
  assert (n = m) as <-.
  { destruct (Nat.lt_trichotomy n m) as [lt|[eq|gt]]; [|exact eq|]; exfalso.
    - assert (n * F + F <= m * F) by nia. lia.
    - assert (m * F + F <= n * F) by nia. lia. }
  assert (g a = g b) by lia.
  f_equal. apply apart. rewrite same_y, H. reflexivity.
Qed.

(** The definition of Chapter 0 follows.  A finite machine whose reading
    stays and somewhere rises is a Thiele machine at its table's price,
    every move that raises the reading needs at least two outside
    states, and the machine is not closed and lossless. *)
Theorem the_definition_follows_from_the_world :
  ax_grows (X:=X) -> ax_distinction X starts ->
  ax_thiele (forced X all eq_dec) starts /\
  (forall s i, ax_exits (X:=X) s i -> 2 <= fan X all eq_dec i) /\
  ~ lossless.
Proof.
  intros grows settles. split; [|split].
  - exact (a_kept_rising_reading_is_enough A P X all finite eq_dec starts grows settles).
  - intros s i up.
    pose proof (a_rising_move_is_priced_by_the_table A P X all finite eq_dec s i grows up) as one.
    destruct (le_lt_dec (fan X all eq_dec i) 1) as [low|high]; [|lia].
    apply (free_exactly_when_one_ticket_covers A P X all finite eq_dec i) in low.
    unfold forced_cost in one, low. congruence.
  - intros closed. exact (a_closed_world_settles_nothing grows closed settles).
Qed.

End World.

Print Assumptions a_closed_world_settles_nothing.
Print Assumptions a_finite_lossless_whole_does_not_merge.
Print Assumptions blank_room_covers_the_merge.
Print Assumptions a_rise_needs_two_blank_outside_states.
Print Assumptions fresh_room_is_enough.
Print Assumptions every_machine_is_part_of_a_lossless_world.
Print Assumptions the_definition_follows_from_the_world.
