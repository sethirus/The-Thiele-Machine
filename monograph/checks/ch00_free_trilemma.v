(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be, its two moves and going in
   (latch_state, closing, close) are restated word for word from
   ch00_the_point.v, and the keep rule word for word from
   ch00_free_alone.v. *)
(** The whole run, and pick two: finite, never forgets, settled for good.

    Taken as given, and stated below as definitions: a world is a type of
    states with exactly one next state for each ([run] steps it); a reading
    is a yes-or-no question asked of a state; a world never forgets when no
    two states land on one ([never_forgets]), and a run never forgets along
    itself when no two of its own states land on one
    ([never_forgets_along]); a run is settled for good when the reading
    starts at no and, from some step on, reads yes at every step
    ([settled_for_good]); a world is finite when a list holds every state
    ([listed]), with no repeats where it says [finite].

    Part 1.  Any world.
      settled_never_comes_back  a run that never forgets along itself and
                                settles something for good never comes back
                                to a state it's been on.
      settled_lands_somewhere_new
                                so it's somewhere new on every step.
      settled_needs_endless_room
                                whatever list of k states is named, the run
                                has left it within k steps.
      never_comes_back_settles, settles_iff_never_comes_back
                                when any two states can be told apart, a run
                                that never comes back settles "has it left
                                its start", so along a run that never
                                forgets, settling something for good and
                                never coming back are the same thing.
      finite_never_forgets_comes_around
                                in a finite world that never forgets, every
                                state comes back within as many steps as
                                there are states.
      finite_never_forgets_power_is_still
                                with k states, k! steps put every state back
                                at once.
      finite_never_forgets_every_state_has_a_past
                                every state has a past.
      finite_never_forgets_returns_forever
                                every run is back at its start again and
                                again, forever.
      the_trilemma_on_a_run     a run whose states all sit in one finite list
                                and that never forgets along itself settles
                                nothing for good, even when the world is
                                endless and the step forgets off the run.
      the_trilemma              a world with a list of every state that
                                never forgets settles nothing for good.
      finite_never_forgets_keeps_every_reading
                                there, a reading that keeps every yes at yes
                                never changes at all.
      a_finite_done_room_is_never_entered
                                in any world that never forgets, a reading
                                whose yes states fit in one finite list and
                                that keeps every yes at yes never goes from
                                no to yes.

    Part 2.  Any two can hold.
      finite_and_settled_but_forgets
                                the point alone, going in, is finite and
                                settles, and it forgets.
      never_forgets_and_settled_but_endless
                                adding one on the whole numbers never
                                forgets and settles "is it past 0", and no
                                list holds the whole numbers.
      keep_never_forgets_settled_endless
                                the keep rule, from the open point with 0
                                outside, never forgets and settles the
                                point, and no list holds its states.
      finite_and_never_forgets_but_nothing_settles
                                swapping two states is finite, never
                                forgets, moves every state, and settles
                                nothing.
      standing_still_settles_nothing
                                standing still never forgets and settles
                                nothing.
      pick_two                  the three can't all hold, and each pair can.
      a_needs_each_hypothesis   settled_never_comes_back needs each of its
                                hypotheses.  Without "starts at no",
                                standing still comes back at once; without
                                "never forgets", the point alone comes back
                                to shut; without "yes for good", the swap
                                turns yes and comes back to no.

    Part 3.  The point and an outside.
      point_with_finite_outside_never_shuts
                                in a whole that never forgets, with a list
                                of every outside state, if shut stays shut
                                (it may switch sides), the point never
                                shuts from any outside state, however the
                                move depends on the outside.
      result_four_again         result 4 of ch00_free_alone.v follows, with
                                repeats allowed in the list.
      point_run_in_finite_room_never_shuts
                                along one run: if the outside states it
                                visits sit in one finite list, the run never
                                forgets along itself, and shut stays shut
                                along it, the point is open at every step.
      point_and_finite_outside_runs_never_shut
                                the same, with a list of every outside state
                                and a whole that never forgets.
      shut_point_needs_endless_outside
                                a point that shuts for good along a run that
                                never forgets visits outside states that no
                                finite list holds.
      shut_point_keeps_the_outside_moving
                                once the point sits shut the same way, the
                                outside is somewhere new on every later
                                step, including the steps where the point
                                stays as it is.
      front_desk_shuts_with_a_counter
                                one new outside state a step is enough: a
                                counter that never forgets, keeps shut shut
                                the way it shut, and shuts the point from
                                outside 0 for good.
      fold_in_moves_like_going_in_with_a_counter
                                a rule that moves exactly like going in from
                                every outside state gets by with a counter
                                too, by Cantor's pairing.

    Part 4.  Pulling on the words.
      both_ways_open_has_open_past
                                if every state has exactly one past as well
                                as one future, and shut stays shut, an open
                                state's past is open.
      both_ways_no_going_in     so, both ways, not every open state can land
                                on shut, whatever the room.
      keep_is_one_way           keep lands nothing on open, so the open
                                point has no past under it.
      both_ways_shutting_has_endless_open_past
                                both ways, a run that shuts for good has an
                                open past that never repeats.
      both_ways_can_still_shut_one_run
                                and it happens: a line on the integers runs
                                both ways, keeps shut shut the way it shut,
                                and shuts one run for good.
      the_shift_both_ways_settles
                                adding one on the integers runs both ways
                                and settles "is it past 0".
      a_schedule_left_out_settles_one_run
                                with a rule that changes with the clock and
                                the clock left out of the count, each step
                                never forgets and one run of a two-state
                                world settles for good, but the step at
                                time 0 opens what was shut.
      a_schedule_that_keeps_shut_shut_never_shuts
                                if every step of such a schedule keeps every
                                yes at yes on a world with a list of every
                                state, nothing goes from no to yes.
      the_clock_is_an_endless_outside
                                counted, the clock is an endless outside.
      the_machine_that_stops    a state with no next state is one more way
                                out: the machine that stops is finite,
                                lands nothing on one, and is shut when it
                                stops.
      answering_what_next_forgets
                                answering "what next" for the stopped state
                                in any way that keeps shut shut forgets.

    Part 5.  When something outside the count picks the next state.
      seq_settled_lands_somewhere_new
                                a sequence of states that never forgets
                                along itself is somewhere new on every step
                                after it settles.
      seq_trilemma, choice_trilemma
                                inside a finite list it settles nothing,
                                and the same holds when each step is picked
                                from several allowed next states, no state
                                entered from two.
      run_is_a_sequence         a run with one next state is such a
                                sequence.
      choice_can_come_back_before_settling
                                with choices, a run that never forgets can
                                come back before it settles.
      the_schedule_run_forgets_along_itself
                                counted as a sequence, the run of the
                                clock-dependent rule enters yes from no and
                                from yes.
      point_with_choices_never_shuts
                                the point with the outside picking: a
                                sequence of whole states inside a finite
                                room, never forgetting along itself, along
                                which shut stays shut, never shuts.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import List Arith Lia Bool PeanoNat ZArith.
From Coq Require Import Arith.Factorial Arith.Cantor.
Import ListNotations.

(* ===================================================================== *)
(** * Part 1.  Any world *)
(* ===================================================================== *)

Section Runs.

Context {X : Type} (f : X -> X).

Fixpoint run (n : nat) (x : X) : X :=
  match n with
  | 0 => x
  | S n => f (run n x)
  end.

Lemma run_add : forall a b x, run (a + b) x = run a (run b x).
Proof. induction a as [| a IH]; intros b x; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma run_shift : forall n x, run (S n) x = run n (f x).
Proof.
  induction n as [| n IH]; intro x; [reflexivity |].
  change (run (S (S n)) x) with (f (run (S n) x)). rewrite IH. reflexivity.
Qed.

(** No two states land on one. *)
Definition never_forgets : Prop := forall x y, f x = f y -> x = y.

(** No two states of this one run land on one. *)
Definition never_forgets_along (x0 : X) : Prop :=
  forall i j, run (S i) x0 = run (S j) x0 -> run i x0 = run j x0.

Lemma never_forgets_along_every_run :
  never_forgets -> forall x0, never_forgets_along x0.
Proof. intros H x0 i j E. apply H. exact E. Qed.

(** Settled for good: starts at no, and from some step on reads yes at
    every step. *)
Definition settled_for_good (r : X -> bool) (x0 : X) : Prop :=
  r x0 = false /\ exists N, forall n, N <= n -> r (run n x0) = true.

(** The book's form: starts at no, turns yes, and once yes stays yes along
    the run. *)
Definition turns_yes_and_stays (r : X -> bool) (x0 : X) : Prop :=
  r x0 = false /\ (exists N, r (run N x0) = true) /\
  (forall n, r (run n x0) = true -> r (run (S n) x0) = true).

Lemma turns_yes_and_stays_is_settled : forall r x0,
  turns_yes_and_stays r x0 -> settled_for_good r x0.
Proof.
  intros r x0 [H0 [[N HN] Hst]]. split; [exact H0 |]. exists N.
  intros n Hn. induction Hn as [| n Hn IH]; [exact HN | apply Hst; exact IH].
Qed.

(** If a run that never forgets is on one state at two times, it was back
    at its start. *)
Lemma back_to_start : forall x0, never_forgets_along x0 ->
  forall i j, i <= j -> run i x0 = run j x0 -> run (j - i) x0 = x0.
Proof.
  intros x0 Hnf i. induction i as [| i IH]; intros j Hij E.
  - rewrite Nat.sub_0_r. symmetry. exact E.
  - destruct j as [| j]; [lia |].
    replace (S j - S i) with (j - i) by lia. apply IH; [lia |]. apply Hnf. exact E.
Qed.

(** Back at the start once, back at the start every lap. *)
Lemma laps : forall p x, run p x = x -> forall k, run (k * p) x = x.
Proof.
  intros p x Hp k. induction k as [| k IH]; [reflexivity |].
  rewrite Nat.mul_succ_l, run_add, Hp. exact IH.
Qed.

(** ** (a) A run that never forgets and settles something for good never
    comes back to any state it has been on. *)
Theorem settled_never_comes_back : forall r x0,
  never_forgets_along x0 -> settled_for_good r x0 ->
  forall i j, i < j -> run i x0 <> run j x0.
Proof.
  intros r x0 Hnf [H0 [N HN]] i j Hij E.
  pose proof (back_to_start x0 Hnf i j (Nat.lt_le_incl _ _ Hij) E) as Hp.
  pose proof (laps (j - i) x0 Hp N) as HL.
  assert (HNp : N <= N * (j - i)) by (assert (1 <= j - i) by lia; nia).
  specialize (HN _ HNp). rewrite HL in HN. congruence.
Qed.

(** So it lands somewhere new on every step, forever. *)
Corollary settled_lands_somewhere_new : forall r x0,
  never_forgets_along x0 -> settled_for_good r x0 ->
  forall n i, i <= n -> run (S n) x0 <> run i x0.
Proof.
  intros r x0 H1 H2 n i Hi E.
  apply (settled_never_comes_back r x0 H1 H2 i (S n)); [lia | symmetry; exact E].
Qed.

Lemma NoDup_map_on : forall {A B : Type} (g : A -> B) (l : list A),
  (forall a b, In a l -> In b l -> g a = g b -> a = b) -> NoDup l -> NoDup (map g l).
Proof.
  intros A B g l. induction l as [| a l IH]; intros Hinj Hnd; simpl; [constructor |].
  inversion Hnd as [| ? ? Hnotin Hl]; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [b [Hb Hbl]].
    assert (a = b) by (apply Hinj; [left; reflexivity | right; exact Hbl | symmetry; exact Hb]).
    subst b. exact (Hnotin Hbl).
  - apply IH; [| exact Hl]. intros u v Hu Hv. apply Hinj; right; assumption.
Qed.

(** Pigeonholes: k + 1 different states do not fit in a room of k. *)
Lemma distinct_states_need_room : forall x0 (l : list X),
  (forall i j, i < j -> j <= length l -> run i x0 <> run j x0) ->
  ~ (forall n, n <= length l -> In (run n x0) l).
Proof.
  intros x0 l Hd Hin.
  set (L := map (fun n => run n x0) (seq 0 (S (length l)))).
  assert (HL : NoDup L).
  { apply NoDup_map_on; [| apply seq_NoDup].
    intros a b Ha Hb E. apply in_seq in Ha, Hb.
    destruct (Nat.lt_total a b) as [H | [H | H]]; [| exact H |].
    - exfalso. apply (Hd a b H); [lia | exact E].
    - exfalso. apply (Hd b a H); [lia | symmetry; exact E]. }
  assert (Hincl : incl L l).
  { intros y Hy. unfold L in Hy. apply in_map_iff in Hy as [n [<- Hn]].
    apply in_seq in Hn. apply Hin. lia. }
  pose proof (NoDup_incl_length HL Hincl) as Hlen.
  unfold L in Hlen. rewrite map_length, seq_length in Hlen. lia.
Qed.

(** Whatever room of k states is named, the run has left it within k
    steps. *)
Corollary settled_needs_endless_room : forall r x0,
  never_forgets_along x0 -> settled_for_good r x0 ->
  forall l : list X, ~ (forall n, n <= length l -> In (run n x0) l).
Proof.
  intros r x0 H1 H2 l. apply distinct_states_need_room.
  intros i j Hij _. exact (settled_never_comes_back r x0 H1 H2 i j Hij).
Qed.

(** The converse: when states can be told apart, a run that never comes
    back settles something for good, namely "has it left the start".  So
    for a run that never forgets, settling something for good and landing
    somewhere new every step are the same thing. *)
Theorem never_comes_back_settles :
  (forall x y : X, {x = y} + {x <> y}) ->
  forall x0, (forall i j, i < j -> run i x0 <> run j x0) ->
  exists r, settled_for_good r x0.
Proof.
  intros dec x0 Hd. exists (fun x => if dec x x0 then false else true). split.
  - destruct (dec x0 x0); [reflexivity | congruence].
  - exists 1. intros n Hn. destruct (dec (run n x0) x0) as [E | E]; [| reflexivity].
    exfalso. apply (Hd 0 n); [lia | symmetry; exact E].
Qed.

Theorem settles_iff_never_comes_back :
  (forall x y : X, {x = y} + {x <> y}) -> forall x0, never_forgets_along x0 ->
  ((exists r, settled_for_good r x0) <-> forall i j, i < j -> run i x0 <> run j x0).
Proof.
  intros dec x0 Hnf. split.
  - intros [r Hr]. exact (settled_never_comes_back r x0 Hnf Hr).
  - apply never_comes_back_settles. exact dec.
Qed.

(** ** (b) A finite world that never forgets comes back around. *)

Definition listed (all : list X) : Prop := forall x, In x all.
Definition finite (all : list X) : Prop := NoDup all /\ listed all.

(** In a finite world any two states are the same or not. *)
Lemma finite_same_or_not : forall all, finite all -> forall x y : X, x = y \/ x <> y.
Proof.
  intros all [Hnd Hall] x y.
  destruct (In_nth all x x (Hall x)) as [i [Hi Ei]].
  destruct (In_nth all y x (Hall y)) as [j [Hj Ej]].
  destruct (Nat.eq_dec i j) as [<- | Hij].
  - left. congruence.
  - right. intro Exy. apply Hij. apply (proj1 (NoDup_nth all x) Hnd i j Hi Hj). congruence.
Qed.

Lemma bounded_search : forall (P : nat -> Prop), (forall p, P p \/ ~ P p) ->
  forall n, (exists p, 0 < p <= n /\ P p) \/ (forall p, 0 < p <= n -> ~ P p).
Proof.
  intros P Hdec n. induction n as [| n IH].
  - right. intros p Hp. lia.
  - destruct IH as [[p [Hp HP]] | IH]; [left; exists p; split; [lia | exact HP] |].
    destruct (Hdec (S n)) as [HP | HP]; [left; exists (S n); split; [lia | exact HP] |].
    right. intros p Hp. destruct (Nat.eq_dec p (S n)) as [-> | Hne]; [exact HP | apply IH; lia].
Qed.

(** Every state comes back around, within as many steps as there are
    states. *)
Theorem finite_never_forgets_comes_around : forall all, finite all -> never_forgets ->
  forall x, exists p, 0 < p <= length all /\ run p x = x.
Proof.
  intros all Hfin Hnf x.
  destruct (bounded_search (fun p => run p x = x)
              (fun p => finite_same_or_not all Hfin (run p x) x) (length all)) as [H | H];
    [exact H |].
  exfalso. apply (distinct_states_need_room x all).
  - intros i j Hij Hj E. apply (H (j - i)); [lia |].
    apply (back_to_start x (never_forgets_along_every_run Hnf x) i j); [lia | exact E].
  - intros n _. apply (proj2 Hfin).
Qed.

Lemma divides_fact : forall n p, 0 < p <= n -> exists k, fact n = k * p.
Proof.
  induction n as [| n IH]; intros p Hp; [lia |].
  destruct (Nat.eq_dec p (S n)) as [-> | Hne].
  - exists (fact n). change (fact (S n)) with (S n * fact n). apply Nat.mul_comm.
  - destruct (IH p ltac:(lia)) as [k Hk]. exists (S n * k).
    change (fact (S n)) with (S n * fact n). rewrite Hk. apply Nat.mul_assoc.
Qed.

(** One power of the step puts every state back where it was: with k
    states, k! steps. *)
Theorem finite_never_forgets_power_is_still : forall all, finite all -> never_forgets ->
  forall x, run (fact (length all)) x = x.
Proof.
  intros all Hfin Hnf x.
  destruct (finite_never_forgets_comes_around all Hfin Hnf x) as [p [Hp E]].
  destruct (divides_fact (length all) p Hp) as [k ->]. apply laps. exact E.
Qed.

(** Every state has a past: the step is a shuffle of the states. *)
Theorem finite_never_forgets_every_state_has_a_past : forall all, finite all -> never_forgets ->
  forall y, exists x, f x = y.
Proof.
  intros all Hfin Hnf y.
  destruct (finite_never_forgets_comes_around all Hfin Hnf y) as [p [Hp E]].
  exists (run (p - 1) y). replace p with (S (p - 1)) in E by lia. exact E.
Qed.

(** The run is back at its start again and again, forever. *)
Theorem finite_never_forgets_returns_forever : forall all, finite all -> never_forgets ->
  forall x N, exists n, N <= n /\ run n x = x.
Proof.
  intros all Hfin Hnf x N.
  destruct (finite_never_forgets_comes_around all Hfin Hnf x) as [p [Hp E]].
  exists (N * p). split; [nia | apply laps; exact E].
Qed.

(** ** (c) The three can't all hold.  The sharpest form is about one run:
    a run that stays inside a finite room and never forgets settles
    nothing for good.  The world itself may be endless, and the step may
    forget somewhere off the run. *)
Theorem the_trilemma_on_a_run : forall r x0 (l : list X),
  (forall n, In (run n x0) l) -> never_forgets_along x0 -> ~ settled_for_good r x0.
Proof.
  intros r x0 l Hroom Hnf Hs.
  apply (settled_needs_endless_room r x0 Hnf Hs l). intros n _. apply Hroom.
Qed.

(** The whole-world form.  Only a list of every state is needed, not that
    it has no repeats. *)
Theorem the_trilemma : forall all r x0,
  listed all -> never_forgets -> ~ settled_for_good r x0.
Proof.
  intros all r x0 Hall Hnf.
  apply (the_trilemma_on_a_run r x0 all); [intro n; apply Hall |].
  apply never_forgets_along_every_run. exact Hnf.
Qed.

(** If a reading obeys done-stays-done everywhere, a finite world that
    never forgets never changes it at all: nothing goes from no to yes. *)
Theorem finite_never_forgets_keeps_every_reading : forall all r,
  listed all -> never_forgets ->
  (forall x, r x = true -> r (f x) = true) -> forall x, r (f x) = r x.
Proof.
  intros all r Hall Hnf Hkeep x.
  destruct (r x) eqn:Ex; [apply Hkeep; exact Ex |].
  destruct (r (f x)) eqn:Efx; [| reflexivity]. exfalso.
  apply (the_trilemma all r x Hall Hnf). split; [exact Ex |].
  exists 1. intros n Hn. destruct n as [| n]; [lia |].
  rewrite run_shift. clear Hn. induction n as [| n IH]; [exact Efx |].
  change (run (S n) (f x)) with (f (run n (f x))). apply Hkeep. exact IH.
Qed.

(** Only the done room has to be finite for that.  The rest of the world
    may be endless: a world that never forgets moves nothing into a done
    room of any fixed size.  This is the book's chairs run backwards, in
    any world. *)
Theorem a_finite_done_room_is_never_entered : forall (l : list X) r,
  (forall x, r x = true -> In x l) -> never_forgets ->
  (forall x, r x = true -> r (f x) = true) -> forall x, r x = false -> r (f x) = false.
Proof.
  intros l r Hdone Hnf Hkeep x Hx.
  destruct (r (f x)) eqn:Efx; [exfalso | reflexivity].
  assert (Hyes : forall n, r (run n (f x)) = true).
  { induction n as [| n IH]; [exact Efx |].
    change (run (S n) (f x)) with (f (run n (f x))). apply Hkeep. exact IH. }
  apply (the_trilemma_on_a_run r x (x :: l)).
  - intros [| n]; [left; reflexivity | right]. rewrite run_shift. apply Hdone. apply Hyes.
  - apply never_forgets_along_every_run. exact Hnf.
  - split; [exact Hx |]. exists 1. intros n Hn. destruct n as [| n]; [lia |].
    rewrite run_shift. apply Hyes.
Qed.

End Runs.

Lemma listed_prod : forall {A B : Type} (la : list A) (lb : list B),
  listed la -> listed lb -> listed (list_prod la lb).
Proof. intros A B la lb Ha Hb [a b]. apply in_prod; [apply Ha | apply Hb]. Qed.

Lemma no_list_of_nat : forall l : list nat, ~ listed l.
Proof.
  intros l H.
  assert (Hle : forall x, In x l -> x <= fold_right plus 0 l).
  { clear H. induction l as [| a l IH]; intros x Hx; [destruct Hx |].
    destruct Hx as [<- | Hx]; simpl; [lia | specialize (IH x Hx); lia]. }
  specialize (Hle _ (H (S (fold_right plus 0 l)))). lia.
Qed.

(* ===================================================================== *)
(** * Part 2.  Any two can hold *)
(* ===================================================================== *)

Inductive latch_state : Type := open_both | closed_is | closed_isnt.

Definition shut (s : latch_state) : bool :=
  match s with open_both => false | _ => true end.

Definition latch_all : list latch_state := [open_both; closed_is; closed_isnt].

Lemma latch_finite : finite latch_all.
Proof.
  split; [| intros []; simpl; auto].
  repeat constructor; simpl; intuition discriminate.
Qed.

Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

(** ** Finite and settled, but it forgets: the point alone, going in. *)
Definition going_in (s : latch_state) : latch_state := close s close_is.

Lemma going_in_run : forall n, run going_in (S n) open_both = closed_is.
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (run going_in (S (S n)) open_both) with (going_in (run going_in (S n) open_both)).
  rewrite IH. reflexivity.
Qed.

Theorem finite_and_settled_but_forgets :
  finite latch_all /\ settled_for_good going_in shut open_both /\ ~ never_forgets going_in.
Proof.
  split; [exact latch_finite |]. split.
  - split; [reflexivity |]. exists 1. intros n Hn. destruct n as [| n]; [lia |].
    rewrite going_in_run. reflexivity.
  - intro H. specialize (H open_both closed_is eq_refl). discriminate.
Qed.

(** ** Never forgets and settled, but endless: the conveyor. *)
Lemma conveyor_run : forall n, run S n 0 = n.
Proof. induction n as [| n IH]; [reflexivity | simpl; now rewrite IH]. Qed.

Theorem never_forgets_and_settled_but_endless :
  never_forgets S /\ settled_for_good S (fun n => negb (n =? 0)) 0 /\
  forall l : list nat, ~ listed l.
Proof.
  split; [intros x y H; injection H; auto |]. split; [| exact no_list_of_nat].
  split; [reflexivity |]. exists 1. intros n Hn. rewrite conveyor_run.
  destruct n; [lia | reflexivity].
Qed.

(** The keep rule of ch00_free_alone.v, run from the open point with an
    empty outside.  It settles the point and never forgets. *)
Definition keep (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => (close open_both c, 2 * n + 1)
  | _ => if match s, c with closed_is, close_is => true
                          | closed_isnt, close_isnt => true
                          | _, _ => false end
         then (s, 2 * n) else (s, n)
  end.

Lemma keep_never_forgets : forall c, never_forgets (keep c).
Proof.
  intros c [s n] [t m] H. destruct s, t, c; simpl in H; injection H; intros;
    first [discriminate | reflexivity | f_equal; lia | exfalso; lia].
Qed.

Lemma keep_run : forall n, run (keep close_is) (S n) (open_both, 0) = (closed_is, 2 ^ n).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (run (keep close_is) (S (S n)) (open_both, 0))
    with (keep close_is (run (keep close_is) (S n) (open_both, 0))).
  rewrite IH. simpl. f_equal; lia.
Qed.

Lemma no_list_of_points_and_nat : forall l : list (latch_state * nat), ~ listed l.
Proof.
  intros l H. apply (no_list_of_nat (map snd l)). intro n.
  apply in_map_iff. exists (open_both, n). split; [reflexivity | apply H].
Qed.

Theorem keep_never_forgets_settled_endless :
  never_forgets (keep close_is) /\
  settled_for_good (keep close_is) (fun w => shut (fst w)) (open_both, 0) /\
  forall l : list (latch_state * nat), ~ listed l.
Proof.
  split; [apply keep_never_forgets |]. split; [| exact no_list_of_points_and_nat].
  split; [reflexivity |]. exists 1. intros n Hn. destruct n as [| n]; [lia |].
  rewrite keep_run. reflexivity.
Qed.

(** ** Finite and never forgets, but nothing settles: the swap. *)
Theorem finite_and_never_forgets_but_nothing_settles :
  finite [true; false] /\ never_forgets negb /\ (forall b, negb b <> b) /\
  forall r x0, ~ settled_for_good negb r x0.
Proof.
  assert (Hl : finite [true; false]).
  { split; [repeat constructor; simpl; intuition discriminate | intros []; simpl; auto]. }
  assert (Hn : never_forgets negb) by (intros [] [] H; simpl in H; congruence).
  split; [exact Hl |]. split; [exact Hn |]. split; [intros []; discriminate |].
  intros r x0. apply (the_trilemma negb [true; false] r x0 (proj2 Hl) Hn).
Qed.

(** The standing-still world counts too: nothing settles. *)
Theorem standing_still_settles_nothing :
  never_forgets (fun s : latch_state => s) /\
  forall r x0, ~ settled_for_good (fun s : latch_state => s) r x0.
Proof.
  assert (Hn : never_forgets (fun s : latch_state => s)) by (intros x y H; exact H).
  split; [exact Hn |]. intros r x0.
  exact (the_trilemma _ latch_all r x0 (proj2 latch_finite) Hn).
Qed.

(** All three can't hold; any two can. *)
Theorem pick_two :
  (forall (X : Type) (f : X -> X) (all : list X) (r : X -> bool) (x0 : X),
      listed all -> never_forgets f -> ~ settled_for_good f r x0) /\
  (exists (X : Type) (f : X -> X) (all : list X) (r : X -> bool) (x0 : X),
      finite all /\ settled_for_good f r x0 /\ ~ never_forgets f) /\
  (exists (X : Type) (f : X -> X) (r : X -> bool) (x0 : X),
      never_forgets f /\ settled_for_good f r x0 /\ forall all : list X, ~ listed all) /\
  (exists (X : Type) (f : X -> X) (all : list X),
      finite all /\ never_forgets f /\ (forall x, f x <> x) /\
      forall r x0, ~ settled_for_good f r x0).
Proof.
  split; [intros X f all r x0; apply the_trilemma |]. split; [| split].
  - exists latch_state, going_in, latch_all, shut, open_both.
    exact finite_and_settled_but_forgets.
  - exists nat, S, (fun n => negb (n =? 0)), 0. exact never_forgets_and_settled_but_endless.
  - exists bool, negb, [true; false]. exact finite_and_never_forgets_but_nothing_settles.
Qed.

(** Each hypothesis of (a) is needed. *)
Theorem a_needs_each_hypothesis :
  (** starting at no: the standing-still world is yes from the start, never
      forgets, and comes back at once *)
  ((forall n, (fun _ : latch_state => true) (run (fun s => s) n closed_is) = true) /\
   never_forgets (fun s : latch_state => s) /\ run (fun s => s) 0 closed_is = run (fun s => s) 1 closed_is) /\
  (** never forgetting: the point alone settles and comes back to shut *)
  (settled_for_good going_in shut open_both /\ run going_in 1 open_both = run going_in 2 open_both) /\
  (** yes for good, not just yes once: the swap never forgets, reads no,
      turns yes, and comes back to no *)
  (never_forgets negb /\ run negb 0 false = false /\ run negb 1 false = true /\
   run negb 2 false = false).
Proof.
  split; [split; [reflexivity | split; [intros x y H; exact H | reflexivity]] |].
  split; [split; [exact (proj1 (proj2 finite_and_settled_but_forgets)) | reflexivity] |].
  split; [intros [] [] H; simpl in H; congruence | repeat split].
Qed.

(* ===================================================================== *)
(** * Part 3.  The point and an outside *)
(* ===================================================================== *)

(** ** (d) With a finite outside and nothing forgotten, the point never
    shuts.  The move may depend on the outside in any way, the outside may
    pick which way the point shuts, and the shut point may even switch
    which way it is shut.  All that is asked is that shut stays shut. *)
Theorem point_with_finite_outside_never_shuts :
  forall (E : Type) (allE : list E) (G : latch_state * E -> latch_state * E),
  listed allE -> never_forgets G ->
  (forall s e, shut s = true -> shut (fst (G (s, e))) = true) ->
  forall e, fst (G (open_both, e)) = open_both.
Proof.
  intros E allE G HE Hnf Hrule e.
  assert (Hk : forall w, shut (fst w) = true -> shut (fst (G w)) = true).
  { intros [s e'] Hs. apply Hrule. exact Hs. }
  pose proof (finite_never_forgets_keeps_every_reading G (list_prod latch_all allE)
                (fun w => shut (fst w)) (listed_prod _ _ (proj2 latch_finite) HE) Hnf Hk
                (open_both, e)) as H.
  simpl in H. destruct (fst (G (open_both, e))); [reflexivity | discriminate | discriminate].
Qed.

(** Result 4 of ch00_free_alone.v follows: there the point had to move like
    going in for every outside state. *)
Definition moves_like_going_in {E : Type} (G : latch_state * E -> latch_state * E)
  (c : closing) : Prop := forall s e, fst (G (s, e)) = close s c.

Corollary result_four_again : forall (E : Type) (allE : list E) (G : latch_state * E -> latch_state * E) c,
  listed allE -> allE <> [] -> never_forgets G -> moves_like_going_in G c -> False.
Proof.
  intros E allE G c HE Hne Hnf Hmv.
  destruct allE as [| e rest]; [contradiction |].
  assert (Hrule : forall s e', shut s = true -> shut (fst (G (s, e'))) = true).
  { intros s e' Hs. rewrite Hmv. destruct s; [discriminate | |]; exact Hs. }
  pose proof (point_with_finite_outside_never_shuts E (e :: rest) G HE Hnf Hrule e) as H.
  rewrite Hmv in H. destruct c; discriminate.
Qed.

(** The run form, which asks the least.  The outside may be endless as a
    type; only the outside states this run visits must fit in a finite
    room.  The step need only never forget along this run, and shut need
    only stay shut along this run.  Then the point is open at every step. *)
Theorem point_run_in_finite_room_never_shuts :
  forall (E : Type) (G : latch_state * E -> latch_state * E) (e0 : E) (room : list E),
  (forall n, In (snd (run G n (open_both, e0))) room) ->
  never_forgets_along G (open_both, e0) ->
  (forall n, shut (fst (run G n (open_both, e0))) = true ->
             shut (fst (run G (S n) (open_both, e0))) = true) ->
  forall n, fst (run G n (open_both, e0)) = open_both.
Proof.
  intros E G e0 room Hroom Hnf Hstay n.
  destruct (shut (fst (run G n (open_both, e0)))) eqn:En.
  - exfalso.
    apply (the_trilemma_on_a_run G (fun w => shut (fst w)) (open_both, e0)
             (list_prod latch_all room)).
    + intro m. destruct (run G m (open_both, e0)) as [s e] eqn:Em.
      apply in_prod; [destruct s; simpl; auto |].
      specialize (Hroom m). rewrite Em in Hroom. exact Hroom.
    + exact Hnf.
    + apply turns_yes_and_stays_is_settled. split; [reflexivity |].
      split; [exists n; exact En | exact Hstay].
  - destruct (fst (run G n (open_both, e0))); [reflexivity | discriminate | discriminate].
Qed.

(** The whole-world form of the run statement. *)
Corollary point_and_finite_outside_runs_never_shut :
  forall (E : Type) (allE : list E) (G : latch_state * E -> latch_state * E) (e0 : E),
  listed allE -> never_forgets G ->
  (forall n, shut (fst (run G n (open_both, e0))) = true ->
             shut (fst (run G (S n) (open_both, e0))) = true) ->
  forall n, fst (run G n (open_both, e0)) = open_both.
Proof.
  intros E allE G e0 HE Hnf Hstay.
  apply (point_run_in_finite_room_never_shuts E G e0 allE); [intro; apply HE | | exact Hstay].
  apply never_forgets_along_every_run. exact Hnf.
Qed.

(** ** With an endless outside, what the shutting costs.  If the point
    shuts for good and nothing is forgotten, the outside states the run
    visits fit in no finite room. *)
Theorem shut_point_needs_endless_outside :
  forall (E : Type) (G : latch_state * E -> latch_state * E) (e0 : E),
  never_forgets_along G (open_both, e0) ->
  settled_for_good G (fun w => shut (fst w)) (open_both, e0) ->
  forall room : list E, ~ (forall n, In (snd (run G n (open_both, e0))) room).
Proof.
  intros E G e0 Hnf Hs room Hroom.
  apply (the_trilemma_on_a_run G (fun w => shut (fst w)) (open_both, e0)
           (list_prod latch_all room)); [| exact Hnf | exact Hs].
  intro m. destruct (run G m (open_both, e0)) as [s e] eqn:Em.
  apply in_prod; [destruct s; simpl; auto |].
  specialize (Hroom m). rewrite Em in Hroom. exact Hroom.
Qed.

(** And it is not paid once.  Once the point is shut and stays shut the
    same way, the outside has to be somewhere new on every later step,
    forever, including the steps where the point stays as it is. *)
Theorem shut_point_keeps_the_outside_moving :
  forall (E : Type) (G : latch_state * E -> latch_state * E) (e0 : E) (N : nat) (s : latch_state),
  never_forgets_along G (open_both, e0) ->
  settled_for_good G (fun w => shut (fst w)) (open_both, e0) ->
  (forall n, N <= n -> fst (run G n (open_both, e0)) = s) ->
  forall i j, N <= i -> i < j ->
  snd (run G i (open_both, e0)) <> snd (run G j (open_both, e0)).
Proof.
  intros E G e0 N s Hnf Hs Hsame i j Hi Hij Esnd.
  apply (settled_never_comes_back G _ _ Hnf Hs i j Hij).
  pose proof (Hsame i Hi) as Hi'. pose proof (Hsame j ltac:(lia)) as Hj'.
  destruct (run G i (open_both, e0)) as [a b], (run G j (open_both, e0)) as [c d].
  simpl in *. subst. reflexivity.
Qed.

(** The keep rule pays a new binary digit on every step after the
    shutting, not one per shutting: the outside reads 1, 2, 4, 8, ...  The
    forced cost is one new outside state per step, and a counter is
    enough.  Here is the front desk of Hilbert's hotel for the point: shut
    states move up one, which frees outside state 0 for the newcomer. *)
Definition front_desk (w : latch_state * nat) : latch_state * nat :=
  match w with
  | (open_both, 0) => (closed_is, 0)
  | (open_both, S n) => (open_both, S n)
  | (closed_is, n) => (closed_is, S n)
  | (closed_isnt, n) => (closed_isnt, n)
  end.

Lemma front_desk_run : forall n, run front_desk (S n) (open_both, 0) = (closed_is, n).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (run front_desk (S (S n)) (open_both, 0))
    with (front_desk (run front_desk (S n) (open_both, 0))).
  rewrite IH. reflexivity.
Qed.

Theorem front_desk_shuts_with_a_counter :
  never_forgets front_desk /\
  (forall s e, s <> open_both -> fst (front_desk (s, e)) = s) /\
  settled_for_good front_desk (fun w => shut (fst w)) (open_both, 0) /\
  forall n, snd (run front_desk (S n) (open_both, 0)) = n.
Proof.
  split; [| split; [| split]].
  - intros [[] [| n]] [[] [| m]] H; simpl in H; try discriminate; try (injection H; intros; subst); auto.
  - intros [] e H; [contradiction | reflexivity | reflexivity].
  - split; [reflexivity |]. exists 1. intros n Hn. destruct n as [| n]; [lia |].
    rewrite front_desk_run. reflexivity.
  - intro n. rewrite front_desk_run. reflexivity.
Qed.

(** And a rule that moves exactly like going in for every outside state
    can also make do with a counter: the road and the old outside are
    folded into one number by Cantor's pairing, and the shut point's
    counter goes up one per step. *)
Definition fold_in (c : closing) (w : latch_state * (nat * nat)) : latch_state * (nat * nat) :=
  match w with
  | (open_both, ab) => (close open_both c, (Cantor.to_nat ab, 0))
  | (s, (a, b)) =>
      if match s, c with closed_is, close_is => true
                       | closed_isnt, close_isnt => true
                       | _, _ => false end
      then (s, (a, S b)) else (s, (a, b))
  end.

Lemma to_nat_inj : forall p q, Cantor.to_nat p = Cantor.to_nat q -> p = q.
Proof.
  intros p q H. rewrite <- (Cantor.cancel_of_to p), <- (Cantor.cancel_of_to q), H.
  reflexivity.
Qed.

Lemma fold_in_run : forall n,
  run (fold_in close_is) (S n) (open_both, (0, 0)) = (closed_is, (0, n)).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (run (fold_in close_is) (S (S n)) (open_both, (0, 0)))
    with (fold_in close_is (run (fold_in close_is) (S n) (open_both, (0, 0)))).
  rewrite IH. reflexivity.
Qed.

Theorem fold_in_moves_like_going_in_with_a_counter : forall c,
  never_forgets (fold_in c) /\ moves_like_going_in (fold_in c) c /\
  forall n, run (fold_in close_is) (S n) (open_both, (0, 0)) = (closed_is, (0, n)).
Proof.
  intro c. split; [| split; [| exact fold_in_run]].
  - intros [s [a b]] [t [a' b']] H.
    destruct s, t, c; cbv beta iota delta [fold_in close] in H; try discriminate.
    all: try (assert (E1 : Cantor.to_nat (a, b) = Cantor.to_nat (a', b')) by congruence;
              apply to_nat_inj in E1; rewrite E1; reflexivity).
    all: injection H as -> ->; reflexivity.
  - intros [] [a b]; destruct c; reflexivity.
Qed.

(* ===================================================================== *)
(** * Part 4.  Pulling on the words *)
(* ===================================================================== *)

(** ** Never forgets, both ways: every state has exactly one past as well
    as one future.  Reversible physics reads it this way. *)
Definition both_ways {X : Type} (f g : X -> X) : Prop :=
  (forall x, g (f x) = x) /\ (forall x, f (g x) = x).

Lemma both_ways_never_forgets : forall {X : Type} (f g : X -> X),
  both_ways f g -> never_forgets f /\ never_forgets g.
Proof.
  intros X f g [Hgf Hfg]. split; intros x y H.
  - rewrite <- (Hgf x), <- (Hgf y), H. reflexivity.
  - rewrite <- (Hfg x), <- (Hfg y), H. reflexivity.
Qed.

(** If shut stays shut, an open whole state's past is open too. *)
Theorem both_ways_open_has_open_past :
  forall (E : Type) (G H : latch_state * E -> latch_state * E),
  both_ways G H -> (forall w, shut (fst w) = true -> shut (fst (G w)) = true) ->
  forall w, shut (fst w) = false -> shut (fst (H w)) = false.
Proof.
  intros E G H [Hgf Hfg] Hrule w Hw.
  destruct (shut (fst (H w))) eqn:E1; [| reflexivity].
  apply Hrule in E1. rewrite Hfg in E1. congruence.
Qed.

(** So going in is impossible both ways, even with an outside that never
    runs out: some open whole state has to stay open, to be the past of
    the others.  No finiteness is assumed. *)
Theorem both_ways_no_going_in :
  forall (E : Type) (G H : latch_state * E -> latch_state * E),
  both_ways G H -> (forall w, shut (fst w) = true -> shut (fst (G w)) = true) ->
  forall e : E, ~ (forall e', shut (fst (G (open_both, e'))) = true).
Proof.
  intros E G H Hb Hrule e Hall.
  pose proof (both_ways_open_has_open_past E G H Hb Hrule (open_both, e) eq_refl) as Hp.
  destruct (H (open_both, e)) as [s e'] eqn:Ew.
  destruct s; [| discriminate | discriminate].
  specialize (Hall e'). rewrite <- Ew, (proj2 Hb) in Hall. discriminate.
Qed.

(** The keep rule is one way only: the open point with any outside has no
    past. *)
Theorem keep_is_one_way : forall c w n, keep c w <> (open_both, n).
Proof. intros c [[] m] n; destruct c; simpl; discriminate. Qed.

Lemma run_undo : forall {X : Type} (G H : X -> X), both_ways G H ->
  forall k w, run G k (run H k w) = w.
Proof.
  intros X G H [Hgf Hfg] k. induction k as [| k IH]; intro w; [reflexivity |].
  rewrite run_shift. change (run H (S k) w) with (H (run H k w)). rewrite Hfg. apply IH.
Qed.

(** A run that shuts for good, both ways, has an endless open past as well
    as an endless shut future. *)
Theorem both_ways_shutting_has_endless_open_past :
  forall (E : Type) (G H : latch_state * E -> latch_state * E) (e0 : E),
  both_ways G H -> (forall w, shut (fst w) = true -> shut (fst (G w)) = true) ->
  settled_for_good G (fun w => shut (fst w)) (open_both, e0) ->
  (forall n, fst (run H n (open_both, e0)) = open_both) /\
  (forall i j, i < j -> run H i (open_both, e0) <> run H j (open_both, e0)).
Proof.
  intros E G H e0 Hb Hrule Hs. split.
  - assert (Hsh : forall n, shut (fst (run H n (open_both, e0))) = false).
    { induction n as [| n IH]; [reflexivity |].
      apply (both_ways_open_has_open_past E G H Hb Hrule). exact IH. }
    intro n. specialize (Hsh n). destruct (fst (run H n (open_both, e0))); try discriminate.
    reflexivity.
  - intros i j Hij Eq.
    assert (HnfH : never_forgets_along H (open_both, e0)).
    { apply never_forgets_along_every_run. exact (proj2 (both_ways_never_forgets G H Hb)). }
    pose proof (back_to_start H _ HnfH i j (Nat.lt_le_incl _ _ Hij) Eq) as Hback.
    assert (HnfG : never_forgets_along G (open_both, e0)).
    { apply never_forgets_along_every_run. exact (proj1 (both_ways_never_forgets G H Hb)). }
    pose proof (run_undo G H Hb (j - i) (open_both, e0)) as U. rewrite Hback in U.
    apply (settled_never_comes_back G _ _ HnfG Hs 0 (j - i)); [lia |].
    rewrite U. reflexivity.
Qed.

(** And it can happen.  Outside: the integers.  One line runs
    ... (open,-1) -> (open,0) -> (shut,1) -> (shut,2) -> ...; everything
    else stands still. *)
Open Scope Z_scope.

Definition line (w : latch_state * Z) : latch_state * Z :=
  let (s, z) := w in
  match s with
  | open_both => if z <? 0 then (open_both, z + 1)
                 else if z =? 0 then (closed_is, 1) else (open_both, z)
  | closed_is => if 1 <=? z then (closed_is, z + 1) else (closed_is, z)
  | closed_isnt => (closed_isnt, z)
  end.

Definition line_back (w : latch_state * Z) : latch_state * Z :=
  let (s, z) := w in
  match s with
  | open_both => if z <=? 0 then (open_both, z - 1) else (open_both, z)
  | closed_is => if z =? 1 then (open_both, 0)
                 else if 2 <=? z then (closed_is, z - 1) else (closed_is, z)
  | closed_isnt => (closed_isnt, z)
  end.

Ltac zcases :=
  repeat match goal with
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         end.

Lemma line_both_ways : both_ways line line_back.
Proof.
  split; intros [s z]; destruct s; simpl; zcases; simpl; zcases;
    first [reflexivity | f_equal; lia | lia | discriminate].
Qed.

Lemma line_run : forall n : nat,
  run line (S n) (open_both, 0) = (closed_is, Z.of_nat n + 1).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (run line (S (S n)) (open_both, 0)) with (line (run line (S n) (open_both, 0))).
  rewrite IH. simpl. zcases; [f_equal; lia | lia].
Qed.

Theorem both_ways_can_still_shut_one_run :
  both_ways line line_back /\
  (forall w, shut (fst w) = true -> fst (line w) = fst w) /\
  settled_for_good line (fun w => shut (fst w)) (open_both, 0).
Proof.
  split; [exact line_both_ways |]. split.
  - intros [[] z] H; simpl in *; [discriminate | zcases; reflexivity | reflexivity].
  - split; [reflexivity |]. exists 1%nat. intros n Hn. destruct n as [| n]; [lia |].
    rewrite line_run. reflexivity.
Qed.

(** The shift on the integers settles "is it past 0" both ways. *)
Lemma shift_run : forall n : nat, run Z.succ n 0 = Z.of_nat n.
Proof. induction n as [| n IH]; [reflexivity |]. simpl. rewrite IH. lia. Qed.

Theorem the_shift_both_ways_settles :
  both_ways Z.succ Z.pred /\ settled_for_good Z.succ (fun z => 0 <? z) 0 /\
  forall l : list Z, ~ listed l.
Proof.
  split; [split; intro; lia |]. split.
  - split; [reflexivity |]. exists 1%nat. intros n Hn. rewrite shift_run.
    apply Z.ltb_lt. lia.
  (* SAFE: each whole number n is Z.to_nat of Z.of_nat n, which is listed. *)
  - intros l H. apply (no_list_of_nat (map Z.to_nat l)). intro n.
    apply in_map_iff. exists (Z.of_nat n). split; [apply Nat2Z.id | apply H].
Qed.

Close Scope Z_scope.

(** ** The rule changes with the clock, and the clock is left out.  Then
    each step never forgets, the world is finite, and one run settles for
    good.  But the same step opens what was shut. *)
Definition schedule (t : nat) (b : bool) : bool :=
  match t with 0 => negb b | _ => b end.

Fixpoint srun (n : nat) (b : bool) : bool :=
  match n with 0 => b | S n => schedule n (srun n b) end.

Theorem a_schedule_left_out_settles_one_run :
  (forall t, never_forgets (schedule t)) /\ finite [true; false] /\
  srun 0 false = false /\ (forall n, (1 <= n)%nat -> srun n false = true) /\
  schedule 0 true = false.
Proof.
  split; [intros [| t] [] [] H; simpl in H; congruence |].
  split; [split; [repeat constructor; simpl; intuition discriminate | intros []; simpl; auto] |].
  split; [reflexivity |]. split; [| reflexivity].
  intros n Hn. destruct n as [| n]; [lia |]. clear Hn.
  induction n as [| n IH]; [reflexivity |]. simpl in *. exact IH.
Qed.

(** If every step of the schedule keeps shut shut, nothing shuts. *)
Theorem a_schedule_that_keeps_shut_shut_never_shuts :
  forall (X : Type) (all : list X) (sched : nat -> X -> X) (r : X -> bool),
  listed all -> (forall t, never_forgets (sched t)) ->
  (forall t x, r x = true -> r (sched t x) = true) ->
  forall t x, r x = false -> r (sched t x) = false.
Proof.
  intros X all sched r Hall Hnf Hk t x Hx.
  rewrite (finite_never_forgets_keeps_every_reading (sched t) all r Hall (Hnf t) (Hk t) x).
  exact Hx.
Qed.

(** Put the clock back in and it is the endless outside again. *)
Definition with_clock (w : bool * nat) : bool * nat := (schedule (snd w) (fst w), S (snd w)).

Theorem the_clock_is_an_endless_outside :
  never_forgets with_clock /\
  settled_for_good with_clock fst (false, 0%nat) /\
  forall l : list (bool * nat), ~ listed l.
Proof.
  split; [| split].
  - intros [b t] [b' t'] H. unfold with_clock in H. simpl in H. injection H as Hb Ht.
    subst t'. destruct t; simpl in Hb; [destruct b, b'; simpl in Hb; congruence | subst; reflexivity].
  - split; [reflexivity |]. exists 1%nat. intros n Hn.
    assert (Hr : forall m, run with_clock (S m) (false, 0%nat) = (true, S m)).
    { induction m as [| m IH]; [reflexivity |].
      change (run with_clock (S (S m)) (false, 0%nat))
        with (with_clock (run with_clock (S m) (false, 0%nat))).
      rewrite IH. reflexivity. }
    destruct n as [| n]; [lia |]. rewrite Hr. reflexivity.
  - intros l H. apply (no_list_of_nat (map snd l)). intro n.
    apply in_map_iff. exists (false, n). split; [reflexivity | apply H].
Qed.

(** ** A state with no next state.  The machine that stops gets out of all
    three: finite, nothing lands on one, and the answer is settled when it
    stops. *)
Fixpoint prun {X : Type} (g : X -> option X) (n : nat) (x : X) : option X :=
  match n with
  | 0 => Some x
  | S n => match prun g n x with Some y => g y | None => None end
  end.

Definition never_forgets_partial {X : Type} (g : X -> option X) : Prop :=
  forall x y z, g x = Some z -> g y = Some z -> x = y.

Definition stop_step (s : latch_state) : option latch_state :=
  match s with open_both => Some closed_is | _ => None end.

Theorem the_machine_that_stops :
  finite latch_all /\ never_forgets_partial stop_step /\
  prun stop_step 1 open_both = Some closed_is /\
  forall n, (2 <= n)%nat -> prun stop_step n open_both = None.
Proof.
  split; [exact latch_finite |]. split.
  - intros [] [] z H1 H2; simpl in *; congruence.
  - split; [reflexivity |]. intros n Hn.
    do 2 (destruct n as [| n]; [lia |]). clear Hn.
    induction n as [| n IH]; [reflexivity | simpl in *; rewrite IH; reflexivity].
Qed.

(** Answer "what next" for the stopped state in any way that keeps shut
    shut, and it forgets. *)
Theorem answering_what_next_forgets : forall g : latch_state -> latch_state,
  (forall s z, stop_step s = Some z -> g s = z) ->
  (forall s, shut s = true -> shut (g s) = true) -> ~ never_forgets g.
Proof.
  intros g Hext Hrule Hnf.
  pose proof (finite_never_forgets_keeps_every_reading g latch_all shut
                (proj2 latch_finite) Hnf Hrule open_both) as H.
  rewrite (Hext open_both closed_is eq_refl) in H. discriminate.
Qed.

(* ===================================================================== *)
(** * Part 5.  When the outside picks the next state *)
(* ===================================================================== *)

(** Let a state have several allowed next states, and let something
    outside the count pick one each step.  A run is then any endless
    sequence of states.  It never forgets when no state of it is entered
    from two different states of it. *)

Section Sequences.

Context {X : Type}.

Definition seq_never_forgets (s : nat -> X) : Prop :=
  forall i j, s (S i) = s (S j) -> s i = s j.

Definition seq_settled_for_good (r : X -> bool) (s : nat -> X) : Prop :=
  r (s 0) = false /\ exists N, forall n, N <= n -> r (s n) = true.

Lemma seq_back : forall s, seq_never_forgets s ->
  forall m i j, m <= i -> m <= j -> s i = s j -> s (i - m) = s (j - m).
Proof.
  intros s Hnf m. induction m as [| m IH]; intros i j Hi Hj E.
  - rewrite !Nat.sub_0_r. exact E.
  - destruct i as [| i]; [lia |]. destruct j as [| j]; [lia |].
    simpl. apply IH; [lia | lia |]. apply Hnf. exact E.
Qed.

(** One repeat repeats everything before it. *)
Lemma seq_period : forall s, seq_never_forgets s -> forall i j, i < j -> s i = s j ->
  forall m, m <= i -> s m = s (m + (j - i)).
Proof.
  intros s Hnf i j Hij E m Hm.
  pose proof (seq_back s Hnf (i - m) i j ltac:(lia) ltac:(lia) E) as H.
  replace (i - (i - m)) with m in H by lia.
  replace (j - (i - m)) with (m + (j - i)) in H by lia. exact H.
Qed.

Lemma seq_laps : forall s, seq_never_forgets s -> forall i j, i < j -> s i = s j ->
  forall q, q * (j - i) <= i + (j - i) -> s (q * (j - i)) = s 0.
Proof.
  intros s Hnf i j Hij E q. remember (j - i) as p eqn:Hp.
  induction q as [| q IH]; intro Hq; [reflexivity |].
  rewrite Nat.mul_succ_l in *.
  assert (Hle : q * p <= i) by lia.
  pose proof (seq_period s Hnf i j Hij E (q * p) Hle) as Hper. rewrite <- Hp in Hper.
  rewrite <- Hper. apply IH. lia.
Qed.

(** After it settles, a run that never forgets lands somewhere new on
    every step.  Before it settles it may come back. *)
Theorem seq_settled_lands_somewhere_new : forall r s N, seq_never_forgets s ->
  r (s 0) = false -> (forall n, N <= n -> r (s n) = true) ->
  forall i j, N <= i -> i < j -> s i <> s j.
Proof.
  intros r s N Hnf H0 HN i j Hi Hij E.
  pose proof (Nat.div_mod N (j - i) ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound N (j - i) ltac:(lia)) as Hmb.
  rewrite Nat.mul_comm in Hdm.
  assert (Hq1 : N <= S (N / (j - i)) * (j - i)) by (rewrite Nat.mul_succ_l; lia).
  assert (Hq2 : S (N / (j - i)) * (j - i) <= i + (j - i)) by (rewrite Nat.mul_succ_l; lia).
  pose proof (seq_laps s Hnf i j Hij E _ Hq2) as Hs.
  specialize (HN _ Hq1). rewrite Hs in HN. congruence.
Qed.

Lemma seq_distinct_need_room : forall (s : nat -> X) N (l : list X),
  (forall i j, i < j -> j <= length l -> s (N + i) <> s (N + j)) ->
  ~ (forall n, n <= length l -> In (s (N + n)) l).
Proof.
  intros s N l Hd Hin.
  set (L := map (fun n => s (N + n)) (seq 0 (S (length l)))).
  assert (HL : NoDup L).
  { apply NoDup_map_on; [| apply seq_NoDup].
    intros a b Ha Hb E. apply in_seq in Ha, Hb.
    destruct (Nat.lt_total a b) as [H | [H | H]]; [| exact H |].
    - exfalso. apply (Hd a b H); [lia | exact E].
    - exfalso. apply (Hd b a H); [lia | symmetry; exact E]. }
  assert (Hincl : incl L l).
  { intros y Hy. unfold L in Hy. apply in_map_iff in Hy as [n [<- Hn]].
    apply in_seq in Hn. apply Hin. lia. }
  pose proof (NoDup_incl_length HL Hincl) as Hlen.
  unfold L in Hlen. rewrite map_length, seq_length in Hlen. lia.
Qed.

(** The trilemma still holds when the outside picks: a run inside a finite
    room that never forgets settles nothing for good. *)
Theorem seq_trilemma : forall r (s : nat -> X) (l : list X),
  (forall n, In (s n) l) -> seq_never_forgets s -> ~ seq_settled_for_good r s.
Proof.
  intros r s l Hroom Hnf [H0 [N HN]].
  apply (seq_distinct_need_room s N l).
  - intros i j Hij _. apply (seq_settled_lands_somewhere_new r s N Hnf H0 HN); lia.
  - intros n _. apply Hroom.
Qed.

(** Several allowed next states, and no state can be entered from two
    different states. *)
Definition rel_never_forgets (R : X -> X -> Prop) : Prop :=
  forall x y z, R x z -> R y z -> x = y.

Definition follows (R : X -> X -> Prop) (s : nat -> X) : Prop :=
  forall n, R (s n) (s (S n)).

Lemma follows_never_forgets : forall R s,
  rel_never_forgets R -> follows R s -> seq_never_forgets s.
Proof.
  intros R s HR Hf i j E. apply (HR _ _ (s (S i))); [apply Hf | rewrite E; apply Hf].
Qed.

Theorem choice_trilemma : forall (all : list X) (R : X -> X -> Prop) r s,
  listed all -> rel_never_forgets R -> follows R s -> ~ seq_settled_for_good r s.
Proof.
  intros all R r s Hall HR Hf.
  apply (seq_trilemma r s all); [intro n; apply Hall |].
  exact (follows_never_forgets R s HR Hf).
Qed.

End Sequences.

(** A run with one next state is one of these sequences. *)
Lemma run_is_a_sequence : forall {X : Type} (f : X -> X) x0,
  never_forgets_along f x0 <-> seq_never_forgets (fun n => run f n x0).
Proof. intros X f x0. split; intros H i j E; exact (H i j E). Qed.

(** With a choice, coming back before settling is possible.  The world:
    0 may go to 1 or to 2, 1 goes to 0, and from 2 on each n goes to n + 1.
    No state is entered from two different states.  The run 0 1 0 1 0 2 3
    4 ... comes back to 0 and to 1, then settles "is it 2 or more" for
    good. *)
Definition wander_move (x y : nat) : Prop :=
  (x = 0 /\ y = 1) \/ (x = 1 /\ y = 0) \/ (x = 0 /\ y = 2) \/ (2 <= x /\ y = S x).

Definition wander (n : nat) : nat :=
  match n with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0
  | S (S (S (S (S k)))) => k + 2
  end.

Theorem choice_can_come_back_before_settling :
  rel_never_forgets wander_move /\ (forall x, exists y, wander_move x y) /\
  follows wander_move wander /\
  seq_settled_for_good (fun v => 2 <=? v) wander /\
  wander 0 = wander 2.
Proof.
  split; [| split; [| split; [| split]]].
  - intros x y z Hx Hy. unfold wander_move in *. lia.
  - intro x. destruct x as [| [| x]].
    + exists 1. left. auto.
    + exists 0. right. left. auto.
    + exists (S (S (S x))). right. right. right. lia.
  - intro n. destruct n as [| [| [| [| [| n]]]]]; unfold wander_move; simpl; lia.
  - split; [reflexivity |]. exists 5. intros n Hn.
    destruct n as [| [| [| [| [| n]]]]]; try lia.
    change (wander (S (S (S (S (S n)))))) with (n + 2). rewrite Nat.add_comm. reflexivity.
  - reflexivity.
Qed.

(** The schedule left out (Part 4) is caught when the run itself is
    counted: it enters "yes" from "no" and from "yes". *)
Theorem the_schedule_run_forgets_along_itself :
  ~ seq_never_forgets (fun n => srun n false).
Proof. intro H. specialize (H 0 1 eq_refl). discriminate. Qed.

(** The point again, with the outside picking: a sequence of whole states
    inside a finite room that never forgets, along which shut stays shut,
    never shuts. *)
Theorem point_with_choices_never_shuts :
  forall (E : Type) (s : nat -> latch_state * E) (room : list E),
  fst (s 0) = open_both ->
  (forall n, In (snd (s n)) room) -> seq_never_forgets s ->
  (forall n, shut (fst (s n)) = true -> shut (fst (s (S n))) = true) ->
  forall n, fst (s n) = open_both.
Proof.
  intros E s room H0 Hroom Hnf Hstay n.
  destruct (shut (fst (s n))) eqn:En.
  - exfalso.
    apply (seq_trilemma (fun w => shut (fst w)) s (list_prod latch_all room)).
    + intro m. destruct (s m) as [a e] eqn:Em.
      apply in_prod; [destruct a; simpl; auto |].
      specialize (Hroom m). rewrite Em in Hroom. exact Hroom.
    + exact Hnf.
    + split; [rewrite H0; reflexivity |]. exists n. intros m Hm.
      induction Hm as [| m Hm IH]; [exact En | apply Hstay; exact IH].
  - destruct (fst (s n)); [reflexivity | discriminate | discriminate].
Qed.

(* ===================================================================== *)

(** * Every result, checked *)
Print Assumptions run_add.
Print Assumptions run_shift.
Print Assumptions never_forgets_along_every_run.
Print Assumptions turns_yes_and_stays_is_settled.
Print Assumptions back_to_start.
Print Assumptions laps.
Print Assumptions settled_never_comes_back.
Print Assumptions settled_lands_somewhere_new.
Print Assumptions NoDup_map_on.
Print Assumptions distinct_states_need_room.
Print Assumptions settled_needs_endless_room.
Print Assumptions never_comes_back_settles.
Print Assumptions settles_iff_never_comes_back.
Print Assumptions finite_same_or_not.
Print Assumptions bounded_search.
Print Assumptions finite_never_forgets_comes_around.
Print Assumptions divides_fact.
Print Assumptions finite_never_forgets_power_is_still.
Print Assumptions finite_never_forgets_every_state_has_a_past.
Print Assumptions finite_never_forgets_returns_forever.
Print Assumptions the_trilemma_on_a_run.
Print Assumptions the_trilemma.
Print Assumptions finite_never_forgets_keeps_every_reading.
Print Assumptions a_finite_done_room_is_never_entered.
Print Assumptions listed_prod.
Print Assumptions no_list_of_nat.
Print Assumptions latch_finite.
Print Assumptions going_in_run.
Print Assumptions finite_and_settled_but_forgets.
Print Assumptions conveyor_run.
Print Assumptions never_forgets_and_settled_but_endless.
Print Assumptions keep_never_forgets.
Print Assumptions keep_run.
Print Assumptions no_list_of_points_and_nat.
Print Assumptions keep_never_forgets_settled_endless.
Print Assumptions finite_and_never_forgets_but_nothing_settles.
Print Assumptions standing_still_settles_nothing.
Print Assumptions pick_two.
Print Assumptions a_needs_each_hypothesis.
Print Assumptions point_with_finite_outside_never_shuts.
Print Assumptions result_four_again.
Print Assumptions point_run_in_finite_room_never_shuts.
Print Assumptions point_and_finite_outside_runs_never_shut.
Print Assumptions shut_point_needs_endless_outside.
Print Assumptions shut_point_keeps_the_outside_moving.
Print Assumptions front_desk_run.
Print Assumptions front_desk_shuts_with_a_counter.
Print Assumptions to_nat_inj.
Print Assumptions fold_in_run.
Print Assumptions fold_in_moves_like_going_in_with_a_counter.
Print Assumptions both_ways_never_forgets.
Print Assumptions both_ways_open_has_open_past.
Print Assumptions both_ways_no_going_in.
Print Assumptions keep_is_one_way.
Print Assumptions run_undo.
Print Assumptions both_ways_shutting_has_endless_open_past.
Print Assumptions line_both_ways.
Print Assumptions line_run.
Print Assumptions both_ways_can_still_shut_one_run.
Print Assumptions shift_run.
Print Assumptions the_shift_both_ways_settles.
Print Assumptions a_schedule_left_out_settles_one_run.
Print Assumptions a_schedule_that_keeps_shut_shut_never_shuts.
Print Assumptions the_clock_is_an_endless_outside.
Print Assumptions the_machine_that_stops.
Print Assumptions answering_what_next_forgets.
Print Assumptions seq_back.
Print Assumptions seq_period.
Print Assumptions seq_laps.
Print Assumptions seq_settled_lands_somewhere_new.
Print Assumptions seq_distinct_need_room.
Print Assumptions seq_trilemma.
Print Assumptions follows_never_forgets.
Print Assumptions choice_trilemma.
Print Assumptions run_is_a_sequence.
Print Assumptions choice_can_come_back_before_settling.
Print Assumptions the_schedule_run_forgets_along_itself.
Print Assumptions point_with_choices_never_shuts.
