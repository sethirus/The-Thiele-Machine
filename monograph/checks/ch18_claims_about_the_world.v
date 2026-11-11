(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, world, sensor, box, checks and conditions as hypotheses and uses only the Coq
   standard library, so it does not import the foundation chain. *)
(** Chapter eighteen: what a record establishes about the machine and about
    the world.

    The machine reads the world only through whatever measures it.  The
    world is any type W; the sensor turns how the world is at a tick into a
    reading ([sense]); each move of the machine is handed the reading of
    the world at its tick ([step]); and the machine has a box.  A history
    is the move made at each tick together with how the world was at that
    tick, and nothing ties the world at one tick to the world at the next
    ([run], [at_tick]).  The box goes up at tick j when it reads down at
    tick j and up at tick j + 1 ([raises_at]).

    A record establishes a claim about the world when, on every history
    from a clean start, the world is as the claim says at every tick where
    the box goes up ([establishes_about_the_world]).  A reading pins a
    claim when every way the world could be that gives that reading makes
    the claim true ([reading_pins]).  A claim about the machine's own state
    is checked on the machine's state, and established is chapter eight's
    condition: up only right after a passing check of that very claim,
    nothing it's about changed in between ([established_on]).

      the_machine_sees_the_world_only_through_the_sensor
                                two histories with the same moves and the
                                same readings give the same state at every
                                tick.
      a_world_claim_is_established_only_through_the_sensor
                                the record establishes a claim about the
                                world exactly when, at every tick where the
                                box goes up, the reading pins the claim:
                                every world the sensor can't tell from the
                                one that was there makes it true.
      a_sensor_that_leaves_the_claim_open_defeats_the_record
                                so if the box ever goes up on a reading that
                                some world where the claim is false also
                                gives, the record doesn't establish it.
      the_record_establishes_claims_about_the_machine_s_own_state
                                a claim about the machine's own state, with
                                a check that says no when it's false and a
                                truth that depends only on what it's about,
                                is true of the machine at every tick where
                                an established box goes up, on every history,
                                whatever the world does.
      the_stored_reading_is_established,
      the_world_can_change_between_the_check_and_the_commit
                                an oven and a machine that reads its sensor,
                                then commits: what the sensor reported is
                                established; whether the oven was hot when
                                the box went up isn't, even with a sensor
                                that reports exactly whether the oven is
                                hot, because the oven can cool between the
                                look and the commit.
      the_oven_is_established_exactly_under_the_assumption_about_the_sensor
                                a machine that commits at the tick it looks
                                establishes that the oven was hot exactly
                                when the sensor reports hot only when the
                                oven is hot, the stated assumption about
                                whatever measured it. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section World.

Variables (W R St I : Type).
Variable sense : W -> R.
Variable step : St -> I -> R -> St.
Variable box : St -> bool.

(** A history: the move made at each tick, with how the world was then. *)
Fixpoint run (h : list (I * W)) (s : St) : St :=
  match h with
  | [] => s
  | (i, w) :: rest => run rest (step s i (sense w))
  end.

Definition at_tick (s0 : St) (h : list (I * W)) (k : nat) : St := run (firstn k h) s0.

Lemma at_tick_cons : forall s0 i w h k,
  at_tick s0 ((i, w) :: h) (S k) = at_tick (step s0 i (sense w)) h k.
Proof. reflexivity. Qed.

Lemma at_tick_succ : forall h s0 k,
  at_tick s0 h (S k) =
    match nth_error h k with
    | Some (i, w) => step (at_tick s0 h k) i (sense w)
    | None => at_tick s0 h k
    end.
Proof.
  induction h as [| [i w] h IH]; intros s0 k.
  - unfold at_tick. simpl. destruct k; reflexivity.
  - destruct k as [| k].
    + reflexivity.
    + rewrite at_tick_cons, IH. simpl nth_error.
      destruct (nth_error h k) as [[i' w'] |]; reflexivity.
Qed.

(** What the machine is handed: each move with the reading at its tick. *)
Definition readings (h : list (I * W)) : list (I * R) :=
  map (fun iw => (fst iw, sense (snd iw))) h.

Theorem the_machine_sees_the_world_only_through_the_sensor :
  forall h1 h2, readings h1 = readings h2 -> forall s0 k, at_tick s0 h1 k = at_tick s0 h2 k.
Proof.
  induction h1 as [| [i1 w1] h1 IH]; intros [| [i2 w2] h2] H s0 k; try discriminate.
  - reflexivity.
  - simpl in H. injection H as Hi Hr Hrest. subst i2.
    destruct k as [| k]; [reflexivity |].
    rewrite !at_tick_cons, Hr. apply IH. exact Hrest.
Qed.

Definition raises_at (s0 : St) (h : list (I * W)) (j : nat) : Prop :=
  j < length h /\ box (at_tick s0 h j) = false /\ box (at_tick s0 h (S j)) = true.

Definition world_at (h : list (I * W)) (j : nat) : option W := option_map snd (nth_error h j).

(** The record establishes a claim about the world. *)
Definition establishes_about_the_world (phi : W -> Prop) : Prop :=
  forall s0 h j w, box s0 = false -> raises_at s0 h j -> world_at h j = Some w -> phi w.

(** Every world that gives this reading makes the claim true. *)
Definition reading_pins (phi : W -> Prop) (r : R) : Prop :=
  forall w, sense w = r -> phi w.

Lemma readings_length : forall h1 h2, readings h1 = readings h2 -> length h1 = length h2.
Proof.
  intros h1 h2 H. rewrite <- (map_length (fun iw => (fst iw, sense (snd iw))) h1),
    <- (map_length (fun iw => (fst iw, sense (snd iw))) h2). exact (f_equal (@length _) H).
Qed.

Theorem a_world_claim_is_established_only_through_the_sensor : forall phi,
  establishes_about_the_world phi <->
  forall s0 h j w, box s0 = false -> raises_at s0 h j -> world_at h j = Some w ->
    reading_pins phi (sense w).
Proof.
  intro phi. split.
  - intros Hest s0 h j w H0 Hj Hw w' Hsame.
    unfold world_at in Hw. destruct (nth_error h j) as [[i w0] |] eqn:Hn; [| discriminate].
    simpl in Hw. injection Hw as <-.
    destruct (nth_error_split h j Hn) as [l1 [l2 [Hh Hlen]]].
    set (h' := l1 ++ (i, w') :: l2).
    assert (Hr : readings h' = readings h).
    { unfold h'. rewrite Hh. unfold readings. rewrite !map_app. simpl. rewrite Hsame. reflexivity. }
    assert (Ht := the_machine_sees_the_world_only_through_the_sensor h' h Hr s0).
    apply (Hest s0 h' j w' H0).
    + destruct Hj as [Hlt [Hd Hu]]. unfold raises_at.
      rewrite (readings_length h' h Hr), !Ht. repeat split; assumption.
    + unfold world_at, h'. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. reflexivity.
  - intros Hpin s0 h j w H0 Hj Hw. exact (Hpin s0 h j w H0 Hj Hw w eq_refl).
Qed.

Theorem a_sensor_that_leaves_the_claim_open_defeats_the_record :
  forall (phi : W -> Prop) s0 h j w w',
    box s0 = false -> raises_at s0 h j -> world_at h j = Some w ->
    sense w' = sense w -> ~ phi w' ->
    ~ establishes_about_the_world phi.
Proof.
  intros phi s0 h j w w' H0 Hj Hw Hsame Hnot Hest.
  apply Hnot. apply (proj1 (a_world_claim_is_established_only_through_the_sensor phi) Hest
                       s0 h j w H0 Hj Hw w' Hsame).
Qed.

(** * Claims about the machine's own state *)

Variables (C D : Type).
Variable check_of : I -> option C.
Variable says_yes : C -> St -> bool.
Variable about : C -> St -> D.
Variable holds : C -> St -> Prop.

Definition passing_check_at (c : C) (s0 : St) (h : list (I * W)) (k : nat) : Prop :=
  exists i w, nth_error h k = Some (i, w) /\ check_of i = Some c /\
              says_yes c (at_tick s0 h k) = true.

(** Chapter eight's condition: up only right after a passing check of that
    very claim, nothing it's about changed in between. *)
Definition established_on (c : C) (s0 : St) (h : list (I * W)) : Prop :=
  forall j, raises_at s0 h j ->
    exists k, k <= j /\ passing_check_at c s0 h k /\
      forall m, k <= m -> m <= j -> about c (at_tick s0 h m) = about c (at_tick s0 h k).

Definition honest (c : C) : Prop := forall s, says_yes c s = true -> holds c s.

(** The claim's truth depends only on what it's about. *)
Definition truth_is_in_what_it_is_about (c : C) : Prop :=
  forall s s', about c s = about c s' -> holds c s -> holds c s'.

Theorem the_record_establishes_claims_about_the_machine_s_own_state :
  forall c s0 h j,
    honest c -> truth_is_in_what_it_is_about c -> established_on c s0 h -> raises_at s0 h j ->
    holds c (at_tick s0 h j).
Proof.
  intros c s0 h j Hhon Habout Hest Hj.
  destruct (Hest j Hj) as [k [Hkj [[i [w [_ [_ Hyes]]]] Hsame]]].
  apply (Habout (at_tick s0 h k)); [symmetry; apply Hsame; lia | apply Hhon; exact Hyes].
Qed.

(** A box raised only by a passing check, at the tick of the check, is
    established on every history. *)
Theorem raising_only_on_a_passing_check_is_established : forall c,
  (forall s i r, box s = false -> box (step s i r) = true ->
     check_of i = Some c /\ says_yes c s = true) ->
  forall s0 h, established_on c s0 h.
Proof.
  intros c Hraise s0 h j [Hlt [Hd Hu]].
  destruct (nth_error h j) as [[i w] |] eqn:Hn.
  - rewrite at_tick_succ, Hn in Hu. destruct (Hraise _ _ _ Hd Hu) as [Hc Hy].
    exists j. split; [lia |]. split.
    + exists i, w. split; [exact Hn |]. split; assumption.
    + intros m H1 H2. assert (m = j) by lia. subst m. reflexivity.
  - apply nth_error_None in Hn. lia.
Qed.

End World.

Arguments at_tick {W R St I} sense step s0 h k.
Arguments raises_at {W R St I} sense step box s0 h j.
Arguments world_at {W I} h j.
Arguments establishes_about_the_world {W R St I} sense step box phi.
Arguments established_on {W R St I} sense step box {C D} check_of says_yes about c s0 h.
Arguments honest {St C} says_yes holds c.
Arguments truth_is_in_what_it_is_about {St C D} about holds c.

(** * An oven *)

Section Oven.

(** Any world with an oven in it, and any sensor that reports hot or not. *)
Variable W : Type.
Variable hot : W -> bool.
Variable sensor : W -> bool.

(** Look, then commit: the machine stores the sensor's reading, and later
    raises its box if the stored reading says hot.  The state is the stored
    reading and the box. *)
Inductive two_moves : Type := look | commit.

Definition look_then_commit (s : bool * bool) (i : two_moves) (r : bool) : bool * bool :=
  match i with
  | look => (r, snd s)
  | commit => (fst s, snd s || fst s)
  end.

Definition the_box (s : bool * bool) : bool := snd s.

Inductive own_claim : Type := the_stored_reading_says_hot.

Definition commit_checks (i : two_moves) : option own_claim :=
  match i with look => None | commit => Some the_stored_reading_says_hot end.

Definition reads_the_store (_ : own_claim) (s : bool * bool) : bool := fst s.

Definition the_store (_ : own_claim) (s : bool * bool) : bool := fst s.

Definition store_says_hot (_ : own_claim) (s : bool * bool) : Prop := fst s = true.

Theorem the_stored_reading_is_established :
  forall s0 h j,
    raises_at sensor look_then_commit the_box s0 h j ->
    established_on sensor look_then_commit the_box commit_checks reads_the_store the_store
      the_stored_reading_says_hot s0 h /\
    store_says_hot the_stored_reading_says_hot (at_tick sensor look_then_commit s0 h j).
Proof.
  intros s0 h j Hj.
  assert (Hest : established_on sensor look_then_commit the_box commit_checks reads_the_store
                   the_store the_stored_reading_says_hot s0 h).
  { apply raising_only_on_a_passing_check_is_established.
    intros [r b] [] x H0 H1; unfold the_box in *; simpl in *.
    - congruence.
    - subst b. simpl in H1. split; [reflexivity | exact H1]. }
  split; [exact Hest |].
  apply (the_record_establishes_claims_about_the_machine_s_own_state W bool (bool * bool) two_moves
           sensor look_then_commit the_box own_claim bool commit_checks reads_the_store the_store
           store_says_hot the_stored_reading_says_hot s0 h j); [| | exact Hest | exact Hj].
  - intros s H. exact H.
  - intros s s' Hs H. unfold the_store, store_says_hot in *. congruence.
Qed.

(** Even a sensor that reports exactly whether the oven is hot doesn't make
    the box vouch for the oven when it goes up: look while it's hot, commit
    after it has cooled. *)
Theorem the_world_can_change_between_the_check_and_the_commit :
  forall warm cold : W, hot warm = true -> hot cold = false ->
    ~ establishes_about_the_world hot look_then_commit the_box (fun w => hot w = true).
Proof.
  intros warm cold Hw Hc Hest.
  assert (Hj : raises_at hot look_then_commit the_box (false, false) [(look, warm); (commit, cold)] 1).
  { unfold raises_at, at_tick, the_box. simpl. rewrite Hw. repeat split; lia. }
  pose proof (Hest (false, false) [(look, warm); (commit, cold)] 1 cold eq_refl Hj eq_refl) as H.
  congruence.
Qed.

(** Look and commit at the same tick: the box goes up on a reading of hot. *)
Inductive one_move : Type := look_and_commit.

Definition look_and_commit_step (b : bool) (_ : one_move) (r : bool) : bool := b || r.

Theorem the_oven_is_established_exactly_under_the_assumption_about_the_sensor :
  establishes_about_the_world sensor look_and_commit_step (fun b => b) (fun w => hot w = true) <->
  (forall w, sensor w = true -> hot w = true).
Proof.
  split.
  - intros Hest w Hs.
    assert (Hj : raises_at sensor look_and_commit_step (fun b => b) false [(look_and_commit, w)] 0).
    { unfold raises_at, at_tick. simpl. unfold look_and_commit_step. rewrite Hs. repeat split; lia. }
    exact (Hest false [(look_and_commit, w)] 0 w eq_refl Hj eq_refl).
  - intros Hassume s0 h j w H0 [Hlt [Hd Hu]] Hw.
    unfold world_at in Hw. destruct (nth_error h j) as [[i w0] |] eqn:Hn; [| discriminate].
    simpl in Hw. injection Hw as <-.
    rewrite at_tick_succ, Hn in Hu. cbv beta in Hd, Hu.
    rewrite Hd in Hu. unfold look_and_commit_step in Hu. simpl in Hu.
    apply Hassume. exact Hu.
Qed.

End Oven.

Print Assumptions at_tick_cons.
Print Assumptions at_tick_succ.
Print Assumptions the_machine_sees_the_world_only_through_the_sensor.
Print Assumptions readings_length.
Print Assumptions a_world_claim_is_established_only_through_the_sensor.
Print Assumptions a_sensor_that_leaves_the_claim_open_defeats_the_record.
Print Assumptions the_record_establishes_claims_about_the_machine_s_own_state.
Print Assumptions raising_only_on_a_passing_check_is_established.
Print Assumptions the_stored_reading_is_established.
Print Assumptions the_world_can_change_between_the_check_and_the_commit.
Print Assumptions the_oven_is_established_exactly_under_the_assumption_about_the_sensor.
