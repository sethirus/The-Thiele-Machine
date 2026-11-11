(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be, its two moves and going in
   (latch_state, closing, close) are restated word for word from
   ch00_the_point.v, and the keep rule word for word from
   ch00_free_alone.v. *)
(** The loopholes: every other reading of the words, tried, and what each
    one does to "a point can't shut for free".

    Taken as given, and stated below as definitions: a world is any type of
    states with one step, and the point is read off a state by a reading
    [r] into its three ways to be; the rule on every state, once shut the
    point stays shut the way it shut ([stays_shut_the_way]), and the weaker
    rule, shut may switch sides but never reopens ([never_reopens]); never
    forgetting, no two states landing on one ([never_forgets]); nothing
    from nowhere, every state has a past ([nothing_from_nowhere]); a finite
    world, a list holding every state, repeats allowed unless it says so
    ([holds_every]).  Each part below is one reading, worked to its end.

    The counting every part leans on.
      the_road_after_shutting_never_repeats,
      a_road_that_never_merges_runs_out_of_shut_states
                                a road from an open point that's shut at
                                times 1 to n and never lands two of its own
                                states on one is in a different state at
                                each of those times, so in a finite world
                                it stays shut at most as many steps as the
                                world's list has shut states in it.
      in_a_finite_world_that_never_forgets_the_point_never_shuts,
      in_a_finite_world_that_never_forgets_the_point_stays_open
                                the master result: in any finite world, read
                                the point any way, with a step that never
                                forgets and never reopens a shut point, the
                                point never shuts, from any start, at any
                                time, however the step depends on the rest
                                of the world.
      on_a_finite_world_a_road_cannot_shut_and_stay_shut
                                the road reading: with no law on states the
                                road never visits, a finite world's road
                                from open can't shut and stay shut unless it
                                lands two of its own states on one.

    (a) Never forgets, and every state has a past.
      a2_alone_it_never_shuts, a3_the_forgotten_road_is_kept_outside,
      a4_a_finite_outside_never_lets_it_shut
                                results 2, 3 and 4 of ch00_free_alone.v
                                still hold, and 4 gets stronger: beside a
                                finite outside the point never shuts at any
                                time from any outside state.
      a5_keep_makes_open_points_from_nowhere
                                result 5 doesn't survive as it stands: keep
                                lands nothing on open.
      a6_with_every_state_having_a_past_going_in_everywhere_is_impossible
                                no world where every state has a past moves
                                the point like going in from every outside
                                state.
      a7_the_conveyor_loses_nothing, a7_the_conveyor_obeys_the_rule,
      a7_on_the_conveyor_every_open_point_shuts,
      a7_the_conveyor_merges_at_the_front_and_the_outside_keeps_it
                                but the conveyor never forgets, gives every
                                state a past, keeps the rule on every state,
                                and shuts every open point, with the road
                                kept outside at the front of the line.
      a8_when_nothing_is_lost_a_shutting_has_an_endless_line_behind_it,
      a8_the_line_is_endless, a8_the_conveyor_is_such_a_world
                                what that costs: when nothing is lost and
                                shut never reopens, one shutting has behind
                                it roads of every length made of different
                                open states, so no finite list holds the
                                open states.  The conveyor meets the
                                premises.
      a9_after_shutting_the_road_never_comes_back
                                and after the shutting the road never comes
                                back to a state it's been in.

    (b) The outside picks which way the point shuts.
      b1_wherever_it_shuts_the_outside_keeps_the_road
                                wherever the point shuts, the two roads into
                                that shut state leave the outside different.
      b2_a_finite_outside_never_lets_it_shut_however_it_picks
                                beside a finite outside it never shuts,
                                however it picks.
      b3_the_outside_can_pick_and_nothing_is_lost
                                with a whole number outside, picking works
                                and nothing is lost.

    (c) Shut may switch sides, but never reopens.
      c1_alone_switching_sides_it_still_never_shuts
                                alone, it never shuts.
      c2_wherever_it_shuts_two_roads_meet_and_the_outside_keeps_them
                                in a whole, wherever it shuts, two of its
                                states meet in the point and the outside
                                keeps them apart.
      c3_switching_sides_the_point_can_keep_whether_it_came_in_for_one_step
                                what's forgotten can be which way it was
                                shut, instead of whether it was open: shut
                                as the point means it just came in, and one
                                step later both shut ways land on shut as
                                not the point.

    (d) Several possible next states.
      d1_alone_with_forks_it_cannot_even_possibly_shut
                                if no two states share a possible next and a
                                shut point may stay as it is, no possible
                                next of the open point is shut.
      d2_in_a_finite_world_with_forks_the_point_cannot_even_possibly_shut
                                in a finite world with no shared next, a
                                next for every state, and shut going only to
                                shut, no open state has a shut possible
                                next.
      d3_sharing_no_next_is_the_stronger_reading,
      d3_the_weaker_reading_allows_a_shared_next
                                "sets of possible states never land on one"
                                follows from "no shared next" when every
                                state has a next, and on an endless world
                                it's strictly weaker.
      d4_alone_the_weaker_reading_never_lets_it_possibly_shut,
      d5_in_a_finite_world_the_weaker_reading_still_never_lets_it_possibly_shut,
      d5_in_a_finite_world_the_two_readings_agree
                                in a finite world whose states can be told
                                apart, with a yes-or-no relation, the two
                                readings agree, and under either one
                                nothing can possibly shut.

    (e) A rule that changes from step to step.
      e1_alone_a_changing_rule_never_shuts_it,
      e2_in_a_finite_world_a_changing_rule_never_shuts_it
                                with the rule as a law at every step, a
                                changing rule changes nothing.
      e3_each_rule_loses_nothing,
      e3_the_road_from_open_shuts_and_stays_shut_the_way_it_shut,
      e3_a_point_shut_before_time_one_reopens,
      e3_and_the_point_keeps_its_road_inside_itself,
      e3_the_clocked_world_loses_nothing,
      e3_at_no_clock_reading_do_two_states_meet,
      e3_the_clock_moves_the_same_on_every_road,
      e3_on_the_clocked_world_the_road_from_open_shuts_and_stays_shut
                                with the rule only as a fact about the road
                                taken, a swap at time 0 shuts the point for
                                good and nothing merges.  The price: the
                                point shut at time 0 reopens, and the clock
                                needs readings that never repeat.
      e4_with_a_clock_that_repeats_no_road_shuts_and_stays_shut
                                in a finite world, with a clock of finitely
                                many readings whose tick never forgets and
                                a rule at each reading that never forgets,
                                no road from an open point shuts and stays
                                shut.

    (f) A world that can end.
      f1_counting_the_end_ending_is_forgetting,
      f1_shut_and_end_forgets_once_the_end_is_counted
                                count the end as a state and ending is
                                forgetting.
      f2_alone_it_can_shut_for_free_if_the_world_ends,
      f3_alone_what_it_shuts_into_ends_at_once,
      f4_if_a_shut_point_must_go_on_ending_does_not_help
                                with the end left uncounted, the point alone
                                can shut, but whatever it shuts into ends at
                                once; if a shut point must go on as itself,
                                ending doesn't help.
      f5_in_a_finite_world_that_can_end_a_shutting_ends_it,
      f5_the_bound_is_not_empty
                                in a finite world that can end, whose step
                                never lands two states on one and never
                                reopens a shut point, once the point shuts
                                the world ends within one more step than
                                its list has shut states.  The point alone
                                that shuts and then ends meets the
                                premises: it shuts at the first step and
                                ends at the second, inside the bound of
                                three.

    (g) The point keeping its own road inside itself.
      g1_after_shutting_no_later_moment_tells_the_roads_apart
                                alone, under the rule, once the point has
                                shut, the two roads are on one state at
                                every later moment.
      g2_no_reading_of_the_point_tells_whether_it_came_in
                                so no yes-or-no reading of the point's
                                state tells whether it just came in.
      g3_with_its_one_place_as_its_inside_it_still_never_shuts
                                with its one place as its only inside, a
                                whole that never forgets and never reopens
                                a shut point never shuts it.
      g4_with_any_finite_inside_it_still_never_shuts,
      g5_with_an_endless_inside_it_shuts_and_keeps_its_road
                                what stops it is having only finitely many
                                ways inside, not having none: any finite
                                inside never shuts, and an endless inside
                                shuts and keeps its road.

    (h) A world that moves by chance.
      h1_the_coin_is_one_to_one_on_spreads,
      h1_the_coin_keeps_shut_shut_and_loses_no_chance,
      h1_after_n_steps_it_is_still_open_with_chance_one_in_two_to_the_n,
      h1_the_coin_does_not_keep_the_even_spread_even,
      h1_on_a_single_road_open_and_shut_share_a_next
                                read "nothing lost" as "two spreads never
                                step to one", and a fair coin shuts the
                                lone point with chance 1 - 1/2^n.  It
                                doesn't keep the even spread even, and open
                                and shut share a possible next.
      h2_if_the_even_spread_stays_even_the_point_never_shuts,
      h2_switching_sides_the_even_spread_still_forbids_shutting,
      h4_if_certainly_open_has_a_past_the_point_never_shuts,
      h4_the_coin_leaves_certainly_open_without_a_past
                                read it as "the even spread stays even", or
                                ask "certainly open" to have a past, and
                                the lone point never moves.
      h3_if_the_even_spread_stays_even_no_open_state_has_any_chance_to_shut
                                in any finite world whose even spread stays
                                even and where a shut point never reopens,
                                no open state has any chance to shut.
      natq_nonneg, qsum_ext, qsum_plus, qsum_zero, qsum_swap, qsum_split,
      qsum_nonneg, qsum_nonneg_zero
                                the sums under h1 and h3.

    (i) Which road pays.
      i1_on_the_conveyor_the_shutting_step_leaves_the_outside_as_it_was
                                on the conveyor the step that shuts leaves
                                the outside as it was; the road that was
                                already shut moves it.
      i2_copying_its_way_from_the_outside_it_shuts_with_the_outside_untouched,
      i2_the_road_is_kept_in_the_agreement_of_the_way_with_the_outside,
      i2_neither_the_point_nor_the_outside_alone_keeps_the_road
                                with the outside picking the way, the point
                                shuts from every outside state with the
                                outside untouched, and the road is kept
                                only in how the point's way and the outside
                                agree.
      i3_if_shutting_leaves_the_outside_untouched_the_road_already_shut_moves_it
                                what's forced: if the shutting step leaves
                                the outside alone, the road already shut
                                moves it.
      i4_with_one_way_of_shutting_the_outside_alone_tells_the_road,
      i4_with_one_way_of_shutting_some_shutting_step_moves_the_outside
                                with one way of shutting, the outside alone
                                tells the road, and some shutting step moves
                                the outside.
      pick_double, pick_double_plus_one
                                the parity lemmas under i2.

    (j) A world whose states may change from step to step.
      j1_every_shutting_costs_one_more_shut_state
                                one step that never forgets, from one world
                                into another whose states are all on a
                                list, never reopening a shut point: take
                                any old states, listed without repeats.
                                The new world's list has at least as many
                                shut entries as those old states have shut
                                ones, plus one for every open one among
                                them that shuts.
      j2_a_world_that_keeps_its_states_has_no_room_for_one_shutting
                                so a world that keeps its states has no room
                                for one shutting.
      j3_one_new_shut_state_is_enough_for_one_shutting
                                and one more shut state is enough, though
                                the new world then has two states that both
                                read shut as the point, a part the point
                                doesn't have.
      filter_orb_length         the counting under j1.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import ZArith QArith Lqa.
From Coq Require Import List Arith Lia Bool PeanoNat.
Import ListNotations.
(* QArith opens Q_scope when it is imported; part (h) opens it again for
   itself and closes it at its end. *)
Close Scope Q_scope.

(* ===================================================================== *)
(** The point, its rule, and the counting every loophole part leans on.

    A world here is any set of states with one step.  The point is read off
    a state by [r]: open, shut as the point, or shut as not the point.  The
    product world (point, outside) is the case [r = fst]; the point alone is
    the case where the state is the point. *)


Inductive latch_state : Type := open_both | closed_is | closed_isnt.

Definition shutb (s : latch_state) : bool :=
  match s with open_both => false | _ => true end.

Lemma shutb_true : forall s, shutb s = true <-> s <> open_both.
Proof. intros []; simpl; split; congruence. Qed.

(** The chapter's rule, for the point alone: once shut, the edge stays shut
    the way it shut. *)
Definition obeys (step : latch_state -> latch_state) : Prop :=
  forall s, s <> open_both -> step s = s.

Definition settles (step : latch_state -> latch_state) : Prop :=
  step open_both <> open_both.

(** A step forgets when two different states land on one. *)
Definition never_forgets {X : Type} (f : X -> X) : Prop :=
  forall x y, f x = f y -> x = y.

(** Nothing comes from nowhere: every state has a past. *)
Definition nothing_from_nowhere {X : Type} (f : X -> X) : Prop :=
  forall y, exists x, f x = y.

Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

(** For a whole world read by [r]: the rule as a law on every state ... *)
Definition stays_shut_the_way {X : Type} (r : X -> latch_state) (G : X -> X) : Prop :=
  forall x, r x <> open_both -> r (G x) = r x.

(** ... and the weaker rule, shut may switch sides but never reopens. *)
Definition never_reopens {X : Type} (r : X -> latch_state) (G : X -> X) : Prop :=
  forall x, r x <> open_both -> r (G x) <> open_both.

Lemma law_never_reopens : forall X (r : X -> latch_state) G,
  stays_shut_the_way r G -> never_reopens r G.
Proof. intros X r G H x Hx. rewrite H; assumption. Qed.

Fixpoint iter {X : Type} (f : X -> X) (n : nat) (x : X) : X :=
  match n with 0 => x | S n => f (iter f n x) end.

Lemma iter_shift : forall X (f : X -> X) n x, iter f (S n) x = iter f n (f x).
Proof. intros X f n. induction n; intro x; simpl; [reflexivity | rewrite <- IHn; reflexivity]. Qed.

Lemma iter_add : forall X (f : X -> X) a b x, iter f (a + b) x = iter f b (iter f a x).
Proof.
  intros X f a b x. revert x. induction a; intro x; simpl; [reflexivity |].
  rewrite IHa. rewrite <- iter_shift. simpl. reflexivity.
Qed.

(** A finite world: a list that holds every state.  The counting below
    never needs the list to be free of repeats, except where it says so. *)
Definition holds_every {X : Type} (all : list X) : Prop := forall x, In x all.

Definition shut_list {X : Type} (r : X -> latch_state) (all : list X) : list X :=
  filter (fun x => shutb (r x)) all.

Lemma in_shut_list : forall X (r : X -> latch_state) all x,
  holds_every all -> r x <> open_both -> In x (shut_list r all).
Proof.
  intros X r all x Hall Hx. unfold shut_list. apply filter_In. split; [apply Hall |].
  apply shutb_true. exact Hx.
Qed.

Lemma shut_list_shut : forall X (r : X -> latch_state) all x,
  In x (shut_list r all) -> r x <> open_both.
Proof.
  intros X r all x H. unfold shut_list in H. apply filter_In in H.
  apply shutb_true. apply H.
Qed.

Lemma NoDup_map_inj : forall {X Y : Type} (f : X -> Y) (l : list X),
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros X Y f l Hinj Hnd. induction Hnd as [| x l Hx Hnd IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hiny]].
  apply Hinj in Hy. subst. contradiction.
Qed.

(** States picked out by time, pairwise different, are free of repeats. *)
Lemma pairwise_NoDup : forall {X : Type} (f : nat -> X) n a,
  (forall i j, a <= i -> i < j -> j < a + n -> f i <> f j) -> NoDup (map f (seq a n)).
Proof.
  intros X f n. induction n as [| n IH]; intros a H; simpl; constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [j [Hj Hin]].
    apply in_seq in Hin. apply (H a j); [lia | lia | lia | symmetry; exact Hj].
  - apply IH. intros i j Hi Hij Hj. apply H; lia.
Qed.

(** * The road lemma *)

(** A road is a list of states in time order, [x 0], [x 1], ...  Suppose
    the point is open at time 0 and shut at times 1 through n, and no step of
    the road lands two of its own states on one.  Then the shut states at
    times 1 through n are all different. *)
Lemma the_road_after_shutting_never_repeats :
  forall {X : Type} (r : X -> latch_state) (x : nat -> X) n,
  r (x 0) = open_both ->
  (forall i, 1 <= i <= n -> r (x i) <> open_both) ->
  (forall i j, i < n -> j < n -> x (S i) = x (S j) -> x i = x j) ->
  forall i d, 1 <= d -> i + d <= n -> x i <> x (i + d).
Proof.
  intros X r x n H0 Hsh Hnm i. induction i as [| i IH]; intros d Hd Hid E.
  - simpl in E. apply (Hsh d); [lia |]. rewrite <- E. exact H0.
  - apply (IH d Hd); [lia |]. apply Hnm; [lia | lia | exact E].
Qed.

(** On a finite world such a road can stay shut for at most as many steps
    as there are shut states. *)
Theorem a_road_that_never_merges_runs_out_of_shut_states :
  forall {X : Type} (all : list X) (r : X -> latch_state) (x : nat -> X) n,
  holds_every all ->
  r (x 0) = open_both ->
  (forall i, 1 <= i <= n -> r (x i) <> open_both) ->
  (forall i j, i < n -> j < n -> x (S i) = x (S j) -> x i = x j) ->
  n <= length (shut_list r all).
Proof.
  intros X all r x n Hall H0 Hsh Hnm.
  assert (Hnd : NoDup (map x (seq 1 n))).
  { apply pairwise_NoDup. intros i j Hi Hij Hj.
    replace j with (i + (j - i)) by lia.
    apply (the_road_after_shutting_never_repeats r x n H0 Hsh Hnm); lia. }
  assert (Hinc : incl (map x (seq 1 n)) (shut_list r all)).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [i [<- Hi]].
    apply in_seq in Hi. apply in_shut_list; [exact Hall | apply Hsh; lia]. }
  pose proof (NoDup_incl_length Hnd Hinc) as Hlen.
  rewrite map_length, seq_length in Hlen. exact Hlen.
Qed.

(** * The master theorem: a finite world that never forgets never shuts *)

(** Any finite world, read by any reading into the three ways to be, whose
    one step never forgets and never reopens a shut point: from every open
    state the point is still open after the step.  The list need not be free
    of repeats, and the step may depend on everything else in the world. *)
Theorem in_a_finite_world_that_never_forgets_the_point_never_shuts :
  forall {X : Type} (all : list X) (r : X -> latch_state) (G : X -> X),
  holds_every all -> never_forgets G -> never_reopens r G ->
  forall x, r x = open_both -> r (G x) = open_both.
Proof.
  intros X all r G Hall Hnf Hnr x Hx.
  destruct (r (G x)) eqn:E; [reflexivity | exfalso | exfalso];
  (set (n := S (length (shut_list r all)));
   assert (Hsh : forall i, 1 <= i <= n -> r (iter G i x) <> open_both);
   [ intros i Hi; destruct i as [| i]; [lia |];
     induction i as [| i IHi]; [simpl; rewrite E; discriminate |];
     change (iter G (S (S i)) x) with (G (iter G (S i) x));
     apply Hnr; apply IHi; lia
   | pose proof (a_road_that_never_merges_runs_out_of_shut_states all r (fun i => iter G i x) n
                   Hall Hx Hsh (fun i j _ _ Hij => Hnf _ _ Hij)) as Hle;
     unfold n in Hle; lia ]).
Qed.

Corollary in_a_finite_world_that_never_forgets_the_point_stays_open :
  forall {X : Type} (all : list X) (r : X -> latch_state) (G : X -> X),
  holds_every all -> never_forgets G -> never_reopens r G ->
  forall x n, r x = open_both -> r (iter G n x) = open_both.
Proof.
  intros X all r G Hall Hnf Hnr x n Hx. induction n as [| n IH]; simpl; [exact Hx |].
  apply (in_a_finite_world_that_never_forgets_the_point_never_shuts all r G); assumption.
Qed.

(** The road reading: no law on states the road never visits, only that
    this one road, once shut, stays shut.  A finite world with one fixed rule
    still can't do it unless the road lands two of its own states on one. *)
Theorem on_a_finite_world_a_road_cannot_shut_and_stay_shut :
  forall {X : Type} (all : list X) (r : X -> latch_state) (G : X -> X) x,
  holds_every all ->
  (forall i j, iter G (S i) x = iter G (S j) x -> iter G i x = iter G j x) ->
  r x = open_both ->
  (forall i, 1 <= i -> r (iter G i x) <> open_both) -> False.
Proof.
  intros X all r G x Hall Hnm Hx Hsh.
  pose proof (a_road_that_never_merges_runs_out_of_shut_states all r (fun i => iter G i x)
                (S (length (shut_list r all))) Hall Hx
                (fun i Hi => Hsh i (proj1 Hi)) (fun i j _ _ => Hnm i j)) as Hle.
  lia.
Qed.

(** The three ways to be, listed. *)
Definition all3 : list latch_state := [open_both; closed_is; closed_isnt].

Lemma all3_holds : holds_every all3.
Proof. intros []; simpl; auto. Qed.

Lemma all3_nodup : NoDup all3.
Proof.
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate | constructor].
Qed.

Lemma prod_holds : forall A B (la : list A) (lb : list B),
  holds_every la -> holds_every lb -> holds_every (list_prod la lb).
Proof. intros A B la lb Ha Hb [a b]. apply in_prod; auto. Qed.

Lemma iter_never_reopens : forall X (r : X -> latch_state) G n y,
  never_reopens r G -> r y <> open_both -> r (iter G n y) <> open_both.
Proof. intros X r G n y H Hy. induction n; simpl; auto. Qed.

(** Two of the same step's arrows landing on one can be pulled back one
    step at a time. *)
Lemma iter_cancel : forall X (G : X -> X) i d y,
  never_forgets G -> iter G i y = iter G (i + d) y -> y = iter G d y.
Proof.
  intros X G i d y Hnf. induction i as [| i IH]; simpl; [auto |].
  intro E. apply IH. apply Hnf. exact E.
Qed.

(* ===================================================================== *)
(** (a) "Nothing is ever lost" read as: the step never forgets, and nothing
    comes from nowhere (every state has a past). *)


Definition nothing_ever_lost {X : Type} (f : X -> X) : Prop :=
  never_forgets f /\ nothing_from_nowhere f.

(** * Results 2, 3 and 4 of ch00_free_alone.v still hold: this reading asks for more *)

Theorem a2_alone_it_never_shuts : forall step,
  obeys step -> nothing_ever_lost step -> step open_both = open_both.
Proof.
  intros step Hob [Hnf _].
  apply (in_a_finite_world_that_never_forgets_the_point_never_shuts all3 (fun s => s) step
           all3_holds Hnf); [| reflexivity].
  intros s Hs. rewrite (Hob s Hs). exact Hs.
Qed.

Theorem a3_the_forgotten_road_is_kept_outside : forall (E : Type) (G : latch_state * E -> latch_state * E),
  nothing_ever_lost G ->
  forall s t e, s <> t -> fst (G (s, e)) = fst (G (t, e)) -> snd (G (s, e)) <> snd (G (t, e)).
Proof.
  intros E G [Hnf _] s t e Hst Hf Hs. apply Hst.
  assert (H : G (s, e) = G (t, e)).
  { destruct (G (s, e)) as [a b], (G (t, e)) as [c d]. simpl in *. subst. reflexivity. }
  apply Hnf in H. injection H. auto.
Qed.

(** Result 4 of ch00_free_alone.v, made stronger: with a finite outside the point never shuts at
    all, from any outside, at any time, however its move depends on the
    outside. *)
Theorem a4_a_finite_outside_never_lets_it_shut : forall (E : Type) (all : list E)
  (G : latch_state * E -> latch_state * E),
  holds_every all -> nothing_ever_lost G -> never_reopens fst G ->
  forall e n, fst (iter G n (open_both, e)) = open_both.
Proof.
  intros E all G Hall [Hnf _] Hnr e n.
  apply (in_a_finite_world_that_never_forgets_the_point_stays_open (list_prod all3 all) fst G);
    [apply prod_holds; [exact all3_holds | exact Hall] | exact Hnf | exact Hnr | reflexivity].
Qed.

(** * Result 5 of ch00_free_alone.v does not survive as it stands *)

Definition keep (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => (close open_both c, 2 * n + 1)
  | _ => if match s, c with closed_is, close_is => true
                          | closed_isnt, close_isnt => true
                          | _, _ => false end
         then (s, 2 * n) else (s, n)
  end.

(** The doubling rule never forgets, but the open states have no past. *)
Theorem a5_keep_makes_open_points_from_nowhere : forall c n,
  forall x, keep c x <> (open_both, n).
Proof.
  intros c n [s m]. destruct s, c; simpl; try discriminate;
    destruct (Nat.even 0); discriminate.
Qed.

(** And no world where nothing comes from nowhere can move the point like
    going in at every outside: the open points would have no past.  This
    needs only that every state has a past, not that nothing is forgotten. *)
Theorem a6_with_every_state_having_a_past_going_in_everywhere_is_impossible :
  forall (E : Type) (e0 : E) (G : latch_state * E -> latch_state * E) (c : closing),
  nothing_from_nowhere G -> (forall s e, fst (G (s, e)) = close s c) -> False.
Proof.
  intros E e0 G c Hsur Hmv. destruct (Hsur (open_both, e0)) as [[s e] H].
  pose proof (Hmv s e) as Hf. rewrite H in Hf. simpl in Hf.
  destruct s, c; discriminate.
Qed.

(** * The conveyor: nothing lost, nothing from nowhere, and the point shuts *)

(** Open with n to go moves up the line; at the front it shuts; a shut
    point counts the steps since it shut. *)
Definition conveyor (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, S n) => (open_both, n)
  | (open_both, 0) => (closed_is, 0)
  | (closed_is, n) => (closed_is, S n)
  | (closed_isnt, n) => (closed_isnt, n)
  end.

Theorem a7_the_conveyor_loses_nothing : nothing_ever_lost conveyor.
Proof.
  split.
  - intros [s n] [t m] H. destruct s, t; destruct n, m; simpl in H;
      inversion H; subst; reflexivity.
  - intros [s n]. destruct s.
    + exists (open_both, S n). reflexivity.
    + destruct n as [| n]; [exists (open_both, 0) | exists (closed_is, n)]; reflexivity.
    + exists (closed_isnt, n). reflexivity.
Qed.

Theorem a7_the_conveyor_obeys_the_rule : stays_shut_the_way fst conveyor.
Proof. intros [s n] Hs. simpl in Hs. destruct s; [congruence | reflexivity | reflexivity]. Qed.

Lemma conveyor_open_counts_down : forall k n,
  iter conveyor k (open_both, k + n) = (open_both, n).
Proof.
  induction k as [| k IH]; intro n; [reflexivity |].
  rewrite iter_shift. simpl. replace (k + n) with (k + n) by lia. apply IH.
Qed.

(** From every open state the point shuts, and stays shut. *)
Theorem a7_on_the_conveyor_every_open_point_shuts : forall n m,
  m >= S n -> fst (iter conveyor m (open_both, n)) = closed_is.
Proof.
  intros n m Hm.
  assert (H0 : iter conveyor n (open_both, n) = (open_both, 0)).
  { pose proof (conveyor_open_counts_down n 0) as H. rewrite Nat.add_0_r in H. exact H. }
  assert (Hshut : forall j k, fst (iter conveyor j (closed_is, k)) = closed_is).
  { induction j as [| j IH]; intro k; [reflexivity |]. rewrite iter_shift. apply IH. }
  replace m with (n + S (m - S n)) by lia. rewrite iter_add, H0, iter_shift. apply Hshut.
Qed.

(** At the front of the line open and shut both go to shut: the point's
    part merges, and the outside keeps the road. *)
Theorem a7_the_conveyor_merges_at_the_front_and_the_outside_keeps_it :
  fst (conveyor (open_both, 0)) = fst (conveyor (closed_is, 0)) /\
  snd (conveyor (open_both, 0)) <> snd (conveyor (closed_is, 0)).
Proof. simpl. split; [reflexivity | discriminate]. Qed.

(** * What a shutting costs when nothing is ever lost: an endless line *)

(** If nothing is ever lost and a shut point never reopens, then a single
    open state that shuts has, behind it, roads of every length made of
    open states that are all different. *)
Theorem a8_when_nothing_is_lost_a_shutting_has_an_endless_line_behind_it :
  forall (X : Type) (r : X -> latch_state) (G : X -> X),
  nothing_ever_lost G -> never_reopens r G ->
  forall x0, r x0 = open_both -> r (G x0) <> open_both ->
  forall k, exists w, iter G k w = x0 /\
    (forall i, i <= k -> r (iter G i w) = open_both) /\
    NoDup (map (fun i => iter G i w) (seq 0 (S k))).
Proof.
  intros X r G [Hnf Hsur] Hnr x0 Hx0 Hsh k.
  assert (Hback : exists w, iter G k w = x0).
  { induction k as [| k IH]; [exists x0; reflexivity |].
    destruct IH as [w Hw]. destruct (Hsur w) as [v Hv]. exists v.
    rewrite iter_shift, Hv. exact Hw. }
  destruct Hback as [w Hw]. exists w. split; [exact Hw | split].
  - intros i Hi. destruct (r (iter G i w)) eqn:E; [reflexivity | exfalso | exfalso];
      (assert (Hk : r (iter G (i + (k - i)) w) <> open_both);
       [ rewrite iter_add; apply iter_never_reopens; [exact Hnr | rewrite E; discriminate]
       | replace (i + (k - i)) with k in Hk by lia; rewrite Hw in Hk; contradiction ]).
  - apply pairwise_NoDup. intros i j _ Hij Hj E.
    assert (Hd : w = iter G (j - i) w).
    { apply (iter_cancel X G i (j - i) w Hnf). replace (i + (j - i)) with j by lia. exact E. }
    assert (Hloop : iter G (j - i) x0 = x0).
    { rewrite <- Hw. rewrite <- iter_add. rewrite Nat.add_comm, iter_add, <- Hd. reflexivity. }
    destruct (j - i) as [| d] eqn:Ed; [lia |].
    rewrite iter_shift in Hloop.
    apply (iter_never_reopens X r G d (G x0) Hnr Hsh). rewrite Hloop. exact Hx0.
Qed.

(** So the open states alone can't be held in any finite list. *)
Corollary a8_the_line_is_endless :
  forall (X : Type) (r : X -> latch_state) (G : X -> X),
  nothing_ever_lost G -> never_reopens r G ->
  forall x0, r x0 = open_both -> r (G x0) <> open_both ->
  forall l : list X, ~ (forall x, r x = open_both -> In x l).
Proof.
  intros X r G Hnl Hnr x0 Hx0 Hsh l Hl.
  destruct (a8_when_nothing_is_lost_a_shutting_has_an_endless_line_behind_it X r G Hnl Hnr x0 Hx0 Hsh
              (length l)) as [w [_ [Hop Hnd]]].
  assert (Hinc : incl (map (fun i => iter G i w) (seq 0 (S (length l)))) l).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [i [<- Hi]]. apply in_seq in Hi.
    apply Hl. apply Hop. lia. }
  pose proof (NoDup_incl_length Hnd Hinc) as Hlen.
  rewrite map_length, seq_length in Hlen. lia.
Qed.

(** The conveyor meets the premises, so the endless line is not empty talk. *)
Example a8_the_conveyor_is_such_a_world :
  nothing_ever_lost conveyor /\ never_reopens fst conveyor /\
  fst (open_both, 0) = open_both /\ fst (conveyor (open_both, 0)) <> open_both.
Proof.
  split; [exact a7_the_conveyor_loses_nothing |]. split.
  - apply law_never_reopens. exact a7_the_conveyor_obeys_the_rule.
  - simpl. split; [reflexivity | discriminate].
Qed.

(** And after the shutting, the road never comes back to a state it has
    been in: an endless road ahead as well as an endless line behind.  Only
    "never forgets" is used. *)
Theorem a9_after_shutting_the_road_never_comes_back :
  forall (X : Type) (r : X -> latch_state) (G : X -> X),
  never_forgets G -> never_reopens r G ->
  forall x0, r x0 = open_both -> r (G x0) <> open_both ->
  forall i j, i < j -> iter G i x0 <> iter G j x0.
Proof.
  intros X r G Hnf Hnr x0 Hx0 Hsh i j Hij.
  assert (Hshut : forall k, 1 <= k <= j -> r (iter G k x0) <> open_both).
  { intros k [Hk _]. destruct k as [| k]; [lia |]. rewrite iter_shift.
    apply iter_never_reopens; assumption. }
  replace j with (i + (j - i)) by lia.
  apply (the_road_after_shutting_never_repeats r (fun k => iter G k x0) j Hx0 Hshut
           (fun a b _ _ E => Hnf _ _ E)); lia.
Qed.

(* ===================================================================== *)
(** (b) The outside picks which way the point shuts, and the point's move
    may depend on the outside in any way at all. *)


Section Whole.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.

(** Whatever the outside picks, wherever the point shuts it lands on the
    shut state it picked, which stays put; the two roads differ only
    outside, so the outside must differ after the step. *)
Theorem b1_wherever_it_shuts_the_outside_keeps_the_road :
  never_forgets G -> stays_shut_the_way fst G ->
  forall e, fst (G (open_both, e)) <> open_both ->
  fst (G (open_both, e)) = fst (G (fst (G (open_both, e)), e)) /\
  snd (G (open_both, e)) <> snd (G (fst (G (open_both, e)), e)).
Proof.
  intros Hnf Hlaw e Hsh.
  destruct (G (open_both, e)) as [z b] eqn:Ea. simpl in *.
  assert (Hz : fst (G (z, e)) = z) by (apply (Hlaw (z, e)); exact Hsh).
  split; [symmetry; exact Hz |].
  intro Hs. destruct (G (z, e)) as [c d] eqn:Eb. simpl in Hz, Hs.
  rewrite <- Hs, Hz in Eb.
  assert (H : (open_both, e) = (z, e)) by (apply Hnf; rewrite Ea, Eb; reflexivity).
  injection H. intro Hoz. apply Hsh. symmetry. exact Hoz.
Qed.

(** With a finite outside, however the move depends on the outside, the
    point never shuts from any start at any time.  Only "never reopens" is
    asked of shut points, so this covers (c) as well. *)
Theorem b2_a_finite_outside_never_lets_it_shut_however_it_picks :
  forall all : list E, holds_every all -> never_forgets G -> never_reopens fst G ->
  forall e n, fst (iter G n (open_both, e)) = open_both.
Proof.
  intros all Hall Hnf Hnr e n.
  apply (in_a_finite_world_that_never_forgets_the_point_stays_open (list_prod all3 all) fst G);
    [apply prod_holds; [exact all3_holds | exact Hall] | exact Hnf | exact Hnr | reflexivity].
Qed.

End Whole.

(** The premises of b1 are met by a world where the outside does pick: an
    even outside shuts the point as the point, an odd one as not the point,
    and the road is written as the last binary digit. *)
Definition pick (n : nat) : latch_state := if Nat.even n then closed_is else closed_isnt.

Definition picked (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, n) => (pick n, 2 * n + 1)
  | (s, n) => (s, 2 * n)
  end.

Theorem b3_the_outside_can_pick_and_nothing_is_lost :
  never_forgets picked /\ stays_shut_the_way fst picked /\
  fst (picked (open_both, 0)) = closed_is /\ fst (picked (open_both, 1)) = closed_isnt.
Proof.
  split; [| split; [| split; reflexivity]].
  - intros [s n] [t m] H. destruct s, t; simpl in H; injection H; intros;
      try lia; try (f_equal; lia);
      unfold pick in *; destruct (Nat.even n), (Nat.even m); discriminate.
  - intros [s n] Hs. simpl in Hs. destruct s; [congruence | reflexivity | reflexivity].
Qed.

(* ===================================================================== *)
(** (c) Shut may switch sides (shut as the point to shut as not the point,
    or back) but never reopens. *)


(** Alone, a point whose step never forgets and never reopens never shuts. *)
Theorem c1_alone_switching_sides_it_still_never_shuts : forall step : latch_state -> latch_state,
  never_forgets step -> never_reopens (fun s => s) step -> step open_both = open_both.
Proof.
  intros step Hnf Hnr.
  exact (in_a_finite_world_that_never_forgets_the_point_never_shuts all3 (fun s => s) step
           all3_holds Hnf Hnr open_both eq_refl).
Qed.

(** In a whole, wherever the point shuts, three states go to two shut
    states, so two of them land on one in the point's part, and the outside
    keeps them apart. *)
Theorem c2_wherever_it_shuts_two_roads_meet_and_the_outside_keeps_them :
  forall (E : Type) (G : latch_state * E -> latch_state * E),
  never_forgets G -> never_reopens fst G ->
  forall e, fst (G (open_both, e)) <> open_both ->
  exists s t, s <> t /\ fst (G (s, e)) = fst (G (t, e)) /\ snd (G (s, e)) <> snd (G (t, e)).
Proof.
  intros E G Hnf Hnr e Ho.
  assert (Hi : fst (G (closed_is, e)) <> open_both) by (apply (Hnr (closed_is, e)); discriminate).
  assert (Hn : fst (G (closed_isnt, e)) <> open_both) by (apply (Hnr (closed_isnt, e)); discriminate).
  assert (Hmeet : exists s t, s <> t /\ fst (G (s, e)) = fst (G (t, e))).
  { destruct (fst (G (open_both, e))) eqn:A; [congruence | |];
    destruct (fst (G (closed_is, e))) eqn:B; try congruence;
    destruct (fst (G (closed_isnt, e))) eqn:C; try congruence;
    first [ exists open_both, closed_is; split; [discriminate | congruence]
          | exists open_both, closed_isnt; split; [discriminate | congruence]
          | exists closed_is, closed_isnt; split; [discriminate | congruence] ]. }
  destruct Hmeet as [s [t [Hst Hf]]]. exists s, t. split; [exact Hst | split; [exact Hf |]].
  intro Hs. apply Hst.
  assert (H : G (s, e) = G (t, e)).
  { destruct (G (s, e)) as [a b], (G (t, e)) as [c d]. simpl in *. subst. reflexivity. }
  apply Hnf in H. injection H. auto.
Qed.

(** What is forgotten may now be which way it was shut rather than whether
    it was open.  This step shuts the point, and afterwards "shut as the
    point" can only have come from open; the merge falls on the two shut
    ways instead. *)
Definition shift (s : latch_state) : latch_state :=
  match s with open_both => closed_is | _ => closed_isnt end.

Theorem c3_switching_sides_the_point_can_keep_whether_it_came_in_for_one_step :
  never_reopens (fun s => s) shift /\ settles shift /\
  (forall s, shift s = closed_is -> s = open_both) /\
  shift closed_is = shift closed_isnt /\ closed_is <> closed_isnt /\
  shift (shift open_both) = closed_isnt.
Proof.
  split; [intros [] H; simpl; congruence |].
  split; [discriminate |].
  split; [intros [] H; simpl in H; congruence |].
  split; [reflexivity | split; [discriminate | reflexivity]].
Qed.

(* ===================================================================== *)
(** (d) A world with several possible next states: a relation, not a
    function.  [R x z] says z is a possible next state of x.

    Two readings of "never forgets" are tested.  The first: no two
    states share a possible next.  And a weaker one: the step, taken on
    sets of possible states, never lands two different sets on one.  For a
    world with one next state both say the same thing as the function
    reading. *)


Section Rel.

Variable X : Type.

Definition rel_never_forgets (R : X -> X -> Prop) : Prop :=
  forall x y z, R x z -> R y z -> x = y.
Definition rel_never_ends (R : X -> X -> Prop) : Prop := forall x, exists z, R x z.
Definition rel_never_reopens (r : X -> latch_state) (R : X -> X -> Prop) : Prop :=
  forall x z, r x <> open_both -> R x z -> r z <> open_both.

Lemma possible_nexts_listed : forall (R : X -> X -> Prop) (P : X -> Prop) (l : list X),
  (forall x, In x l -> exists z, R x z /\ P z) ->
  exists l', Forall2 R l l' /\ forall z, In z l' -> P z.
Proof.
  intros R P l. induction l as [| a l IH]; intro H.
  - exists []. split; [constructor | intros z []].
  - destruct (H a (or_introl eq_refl)) as [b [Hab Hb]].
    destruct IH as [l' [HF HP]]; [intros x Hx; apply H; right; exact Hx |].
    exists (b :: l'). split; [constructor; assumption |].
    intros z [<- | Hz]; [exact Hb | apply HP; exact Hz].
Qed.

Lemma Forall2_in_right : forall (R : X -> X -> Prop) (l l' : list X) z,
  Forall2 R l l' -> In z l' -> exists x, In x l /\ R x z.
Proof.
  intros R l l' z HF. induction HF as [| a b l l' Hab HF IH]; intros Hz; [destruct Hz |].
  destruct Hz as [<- | Hz]; [exists a; split; [left; reflexivity | exact Hab] |].
  destruct (IH Hz) as [x [Hx Hxz]]. exists x. split; [right; exact Hx | exact Hxz].
Qed.

Lemma Forall2_NoDup : forall R, rel_never_forgets R ->
  forall l l', Forall2 R l l' -> NoDup l -> NoDup l'.
Proof.
  intros R Hnf l l' HF. induction HF as [| a b l l' Hab HF IH]; intros Hnd; [constructor |].
  inversion Hnd as [| ? ? Ha Hnd']; subst. constructor; [| apply IH; exact Hnd'].
  intro Hb. destruct (Forall2_in_right R l l' b HF Hb) as [x [Hx Hxb]].
  apply Ha. rewrite (Hnf a x b Hab Hxb). exact Hx.
Qed.

(** The counting.  In a finite world where no two states share a next,
    every state has a next and shut goes to shut, no shut state can be
    reached from an open state alone: the shut states already use up all
    the shut states as their nexts. *)
Lemma no_shut_state_is_reached_from_an_open_one_alone :
  forall (Q : X -> X -> Prop) (all : list X) (r : X -> latch_state),
  NoDup all -> holds_every all -> rel_never_forgets Q -> rel_never_ends Q -> rel_never_reopens r Q ->
  forall x z, r x = open_both -> r z <> open_both -> (forall y, Q y z -> y = x) -> False.
Proof.
  intros Q all r Hnd Hall Hnf Hne Hnr x z Hx Hz Honly.
  set (Sh := shut_list r all).
  destruct (possible_nexts_listed Q (fun w => r w <> open_both) Sh) as [l' [HF HP]].
  { intros y Hy. destruct (Hne y) as [w Hw]. exists w. split; [exact Hw |].
    apply (Hnr y w); [apply (shut_list_shut X r all y Hy) | exact Hw]. }
  assert (Hnd' : NoDup l') by (apply (Forall2_NoDup Q Hnf Sh l' HF); apply NoDup_filter; exact Hnd).
  assert (Hzl : ~ In z l').
  { intro Hin. destruct (Forall2_in_right Q Sh l' z HF Hin) as [y [Hy Hyz]].
    rewrite (Honly y Hyz) in Hy. apply (shut_list_shut X r all x Hy). exact Hx. }
  assert (Hinc : incl (z :: l') Sh).
  { intros w [<- | Hw]; apply in_shut_list; [exact Hall | exact Hz | exact Hall | apply HP; exact Hw]. }
  pose proof (NoDup_incl_length (NoDup_cons z Hzl Hnd') Hinc) as Hlen.
  simpl in Hlen. rewrite <- (Forall2_length HF) in Hlen. lia.
Qed.

(** ** A finite world with forks *)

(** No two states share a possible next, every state has some next, a shut
    point's nexts are shut: then no open state has a shut possible next. *)
Theorem d2_in_a_finite_world_with_forks_the_point_cannot_even_possibly_shut :
  forall (R : X -> X -> Prop) (all : list X) (r : X -> latch_state),
  NoDup all -> holds_every all -> rel_never_forgets R -> rel_never_ends R -> rel_never_reopens r R ->
  forall x z, r x = open_both -> R x z -> r z = open_both.
Proof.
  intros R all r Hnd Hall Hnf Hne Hnr x z Hx Hxz.
  destruct (r z) eqn:Ez; [reflexivity | exfalso | exfalso];
    (apply (no_shut_state_is_reached_from_an_open_one_alone R all r Hnd Hall Hnf Hne Hnr x z Hx);
     [rewrite Ez; discriminate | intros y Hy; exact (Hnf y x z Hy Hxz)]).
Qed.

End Rel.

(** ** The point alone *)

(** If no two states share a possible next, and a shut point may stay as it
    is, then no possible next of the open point is shut.  Nothing else is
    asked: the open point may fork as it likes, and nothing is asked of
    which way it may go. *)
Theorem d1_alone_with_forks_it_cannot_even_possibly_shut :
  forall (R : latch_state -> latch_state -> Prop),
  rel_never_forgets latch_state R ->
  (forall s, s <> open_both -> R s s) ->
  forall z, R open_both z -> z = open_both.
Proof.
  intros R Hnf Hstay z Hz. destruct z; [reflexivity | |].
  - assert (Hs : R closed_is closed_is) by (apply Hstay; discriminate).
    pose proof (Hnf open_both closed_is closed_is Hz Hs). discriminate.
  - assert (Hs : R closed_isnt closed_isnt) by (apply Hstay; discriminate).
    pose proof (Hnf open_both closed_isnt closed_isnt Hz Hs). discriminate.
Qed.

(** ** The weaker reading: sets of possible states never land on one *)

Section Sets.

Variable X : Type.
Variable R : X -> X -> Prop.

Definition img (A : X -> Prop) (z : X) : Prop := exists x, A x /\ R x z.

Definition sets_never_forget : Prop :=
  forall A B : X -> Prop, (forall z, img A z <-> img B z) -> forall x, A x <-> B x.

(** Every world where no two states share a possible next, and every state
    has one, passes this reading. *)
Theorem d3_sharing_no_next_is_the_stronger_reading :
  rel_never_forgets X R -> rel_never_ends X R -> sets_never_forget.
Proof.
  intros Hnf Hne A B Hab x. split; intro Hx.
  - destruct (Hne x) as [z Hz]. destruct (proj1 (Hab z) (ex_intro _ x (conj Hx Hz))) as [y [Hy Hyz]].
    rewrite (Hnf x y z Hz Hyz). exact Hy.
  - destruct (Hne x) as [z Hz]. destruct (proj2 (Hab z) (ex_intro _ x (conj Hx Hz))) as [y [Hy Hyz]].
    rewrite (Hnf x y z Hz Hyz). exact Hy.
Qed.

(** A state with a next that only it can reach is read back from any set's
    image; if every state has one, no two sets land on one. *)
Lemma private_nexts_mean_sets_never_forget : forall p : X -> X,
  (forall x, R x (p x)) -> (forall x y, R y (p x) -> y = x) -> sets_never_forget.
Proof.
  intros p Hp Hpriv A B Hab x.
  assert (K : forall C : X -> Prop, img C (p x) <-> C x).
  { intro C. split; [intros [y [Hy Hr]]; rewrite <- (Hpriv x y Hr); exact Hy |].
    intro Hx. exists x. split; [exact Hx | apply Hp]. }
  rewrite <- (K A), <- (K B). apply Hab.
Qed.

End Sets.

(** The weaker reading really is weaker, in an endless world: 1 and 2 share
    the possible next 0, yet no two sets of states land on one.  (In a
    finite world the two readings agree; see d5.) *)
Definition Rn (x z : nat) : Prop :=
  match x with
  | 0 => z = 1
  | 1 => z = 0 \/ z = 3
  | 2 => z = 0 \/ z = 4
  | S (S (S n)) => z = n + 5
  end.

Definition pn (x : nat) : nat := match x with 0 => 1 | S n => S n + 2 end.

Theorem d3_the_weaker_reading_allows_a_shared_next :
  Rn 1 0 /\ Rn 2 0 /\ sets_never_forget nat Rn /\ ~ rel_never_forgets nat Rn.
Proof.
  assert (Hset : sets_never_forget nat Rn).
  { apply (private_nexts_mean_sets_never_forget nat Rn pn).
    - intros [| [| [| n]]]; simpl; lia.
    - intros x y H. destruct x as [| [| [| n]]], y as [| [| [| m]]]; simpl in H; lia. }
  split; [simpl; lia | split; [simpl; lia | split; [exact Hset |]]].
  intro Hnf. assert (H : 1 = 2) by (apply (Hnf 1 2 0); simpl; lia). discriminate.
Qed.

(** ** The weaker reading in a finite world *)

(** A finite world whose possible nexts are a definite yes or no ([Rb]),
    whose states can be told apart ([eq_dec]), and whose sets of possible
    states never land on one: no open state has a shut possible next. *)
Section FiniteSets.

Variable X : Type.
Variable eq_dec : forall x y : X, {x = y} + {x <> y}.
Variable Rb : X -> X -> bool.
Let R := fun x z => Rb x z = true.

Lemma forallb_false_witness : forall (f : X -> bool) l,
  forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  intros f l. induction l as [| a l IH]; simpl; [discriminate |].
  destruct (f a) eqn:Ea; simpl.
  - intro H. destruct (IH H) as [x [Hx Hfx]]. exists x. split; [right; exact Hx | exact Hfx].
  - intros _. exists a. split; [left; reflexivity | exact Ea].
Qed.

Lemma existsb_false_all : forall (f : X -> bool) l,
  existsb f l = false -> forall x, In x l -> f x = false.
Proof.
  intros f l. induction l as [| a l IH]; simpl; [intros _ x [] |].
  intros H x [<- | Hx]; apply orb_false_iff in H; destruct H as [H1 H2];
    [exact H1 | apply IH; assumption].
Qed.

(** Under the set reading every state has a next only it can reach. *)
Lemma sets_never_forget_gives_private_nexts : forall all : list X,
  holds_every all -> sets_never_forget X R ->
  forall x, exists p, R x p /\ forall y, R y p -> y = x.
Proof.
  intros all Hall Hsets x.
  set (privb := fun p => Rb x p && forallb (fun y => if eq_dec y x then true else negb (Rb y p)) all).
  destruct (existsb privb all) eqn:Hex.
  - apply existsb_exists in Hex. destruct Hex as [p [_ Hp]]. unfold privb in Hp.
    apply andb_true_iff in Hp. destruct Hp as [Hxp Hfa]. exists p. split; [exact Hxp |].
    intros y Hy. rewrite forallb_forall in Hfa. specialize (Hfa y (Hall y)).
    destruct (eq_dec y x) as [E | NE]; [exact E |]. unfold R in Hy. rewrite Hy in Hfa. discriminate.
  - exfalso.
    assert (Heq : forall w, img X R (fun _ => True) w <-> img X R (fun y => y <> x) w).
    { intro w. split; [| intros [y [_ Hy]]; exists y; split; [exact I | exact Hy]].
      intros [y [_ Hy]]. destruct (eq_dec y x) as [-> | NE]; [| exists y; split; assumption].
      pose proof (existsb_false_all privb all Hex w (Hall w)) as Hw. unfold privb in Hw.
      unfold R in Hy. rewrite Hy in Hw. simpl in Hw.
      destruct (forallb_false_witness _ all Hw) as [y' [_ Hy']].
      destruct (eq_dec y' x) as [_ | NE]; [discriminate |].
      exists y'. split; [exact NE | unfold R; destruct (Rb y' w); [reflexivity | discriminate]]. }
    apply (proj1 (Hsets _ _ Heq x) I). reflexivity.
Qed.

Theorem d5_in_a_finite_world_the_weaker_reading_still_never_lets_it_possibly_shut :
  forall (all : list X) (r : X -> latch_state),
  NoDup all -> holds_every all -> sets_never_forget X R -> rel_never_reopens X r R ->
  forall x z, r x = open_both -> R x z -> r z = open_both.
Proof.
  intros all r Hnd Hall Hsets Hnr x z Hx Hxz.
  set (Q := fun s p => R s p /\ forall y, R y p -> y = s).
  assert (HQf : rel_never_forgets X Q).
  { intros a b p [_ Ha] [Hb _]. symmetry. apply Ha. exact Hb. }
  assert (HQe : rel_never_ends X Q).
  { intro a. destruct (sets_never_forget_gives_private_nexts all Hall Hsets a) as [p Hp].
    exists p. exact Hp. }
  assert (HQr : rel_never_reopens X r Q).
  { intros a p Ha [Hap _]. exact (Hnr a p Ha Hap). }
  destruct (r z) eqn:Ez; [reflexivity | exfalso | exfalso];
    (apply (no_shut_state_is_reached_from_an_open_one_alone X Q all r Hnd Hall HQf HQe HQr x z Hx);
     [rewrite Ez; discriminate | intros y [_ Hy]; symmetry; exact (Hy x Hxz)]).
Qed.

(** And in a finite world the weaker reading forbids any shared next. *)
Theorem d5_in_a_finite_world_the_two_readings_agree :
  forall all : list X, NoDup all -> holds_every all ->
  sets_never_forget X R -> rel_never_forgets X R.
Proof.
  intros all Hnd Hall Hsets x y z Hx Hy.
  (* the private nexts of every state use up every state *)
  set (Q := fun s p => R s p /\ forall w, R w p -> w = s).
  assert (HQf : rel_never_forgets X Q) by (intros a b p [_ Ha] [Hb _]; symmetry; apply Ha; exact Hb).
  destruct (possible_nexts_listed X Q (fun _ => True) all) as [l' [HF _]].
  { intros a _. destruct (sets_never_forget_gives_private_nexts all Hall Hsets a) as [p Hp].
    exists p. split; [exact Hp | exact I]. }
  assert (Hnd' : NoDup l') by (apply (Forall2_NoDup X Q HQf all l' HF Hnd)).
  assert (Hlen : length l' = length all) by (symmetry; apply (Forall2_length HF)).
  destruct (in_dec eq_dec z l') as [Hin | Hout].
  - destruct (Forall2_in_right X Q all l' z HF Hin) as [s [_ [_ Hs]]].
    rewrite (Hs x Hx), (Hs y Hy). reflexivity.
  - exfalso.
    assert (Hinc : incl (z :: l') all) by (intros w _; apply Hall).
    pose proof (NoDup_incl_length (NoDup_cons z Hout Hnd') Hinc) as H. simpl in H. lia.
Qed.

End FiniteSets.

(** The point alone under the set reading, with the weaker rule (shut may
    switch sides), as one case of d5. *)
Corollary d4_alone_the_weaker_reading_never_lets_it_possibly_shut :
  forall Rb : latch_state -> latch_state -> bool,
  sets_never_forget latch_state (fun x z => Rb x z = true) ->
  (forall s z, s <> open_both -> Rb s z = true -> z <> open_both) ->
  forall z, Rb open_both z = true -> z = open_both.
Proof.
  intros Rb Hsets Hnr z Hz.
  assert (Hdec : forall x y : latch_state, {x = y} + {x <> y}) by decide equality.
  exact (d5_in_a_finite_world_the_weaker_reading_still_never_lets_it_possibly_shut latch_state Hdec Rb
           all3 (fun s => s) all3_nodup all3_holds Hsets Hnr open_both z eq_refl Hz).
Qed.

(* ===================================================================== *)
(** (e) A world whose rule changes from step to step: a different
    never-forgetting map each time. *)


(** [G t] is the rule used for the step from time t to time t+1. *)
Fixpoint run {X : Type} (G : nat -> X -> X) (n : nat) (x : X) : X :=
  match n with 0 => x | S n => G n (run G n x) end.

(** * With the rule as a law at every step, a changing rule changes nothing *)

Theorem e1_alone_a_changing_rule_never_shuts_it : forall G : nat -> latch_state -> latch_state,
  (forall t, never_forgets (G t)) -> (forall t, obeys (G t)) ->
  forall n, run G n open_both = open_both.
Proof.
  intros G Hnf Hob n. induction n as [| n IH]; simpl; [reflexivity |]. rewrite IH.
  apply (in_a_finite_world_that_never_forgets_the_point_never_shuts all3 (fun s => s) (G n)
           all3_holds (Hnf n)); [| reflexivity].
  intros s Hs. rewrite (Hob n s Hs). exact Hs.
Qed.

Theorem e2_in_a_finite_world_a_changing_rule_never_shuts_it :
  forall (X : Type) (all : list X) (r : X -> latch_state) (G : nat -> X -> X),
  holds_every all -> (forall t, never_forgets (G t)) -> (forall t, never_reopens r (G t)) ->
  forall x n, r x = open_both -> r (run G n x) = open_both.
Proof.
  intros X all r G Hall Hnf Hnr x n Hx. induction n as [| n IH]; simpl; [exact Hx |].
  apply (in_a_finite_world_that_never_forgets_the_point_never_shuts all r (G n) Hall (Hnf n) (Hnr n)).
  exact IH.
Qed.

(** * With the rule only as a fact about the road taken, a changing rule
    shuts the point and nothing ever merges *)

(** At time 0 the rule swaps open with shut as the point; after that it
    leaves everything where it is.  Each rule is one-to-one and onto. *)
Definition swap_in (s : latch_state) : latch_state :=
  match s with open_both => closed_is | closed_is => open_both | closed_isnt => closed_isnt end.

Definition rule_then (t : nat) (s : latch_state) : latch_state :=
  match t with 0 => swap_in s | _ => s end.

Theorem e3_each_rule_loses_nothing : forall t,
  never_forgets (rule_then t) /\ nothing_from_nowhere (rule_then t).
Proof.
  intros [| t]; split.
  - intros [] [] H; simpl in H; congruence.
  - intros []; [exists closed_is | exists open_both | exists closed_isnt]; reflexivity.
  - intros x y H. exact H.
  - intro y. exists y. reflexivity.
Qed.

Theorem e3_the_road_from_open_shuts_and_stays_shut_the_way_it_shut : forall n,
  1 <= n -> run rule_then n open_both = closed_is.
Proof.
  intros n Hn. destruct n as [| n]; [lia |]. induction n as [| n IH]; [reflexivity |].
  change (run rule_then (S (S n)) open_both) with (rule_then (S n) (run rule_then (S n) open_both)).
  rewrite IH by lia. reflexivity.
Qed.

(** The price of the trick: the rule at time 0 reopens a point that was
    already shut, so "once shut, it stays shut" holds on the road from open
    and fails on the road from shut. *)
Theorem e3_a_point_shut_before_time_one_reopens :
  run rule_then 1 closed_is = open_both /\ ~ obeys (rule_then 0).
Proof.
  split; [reflexivity |]. intro H. specialize (H closed_is ltac:(discriminate)). discriminate.
Qed.

(** Here the point does keep its own road inside itself, which (g) shows it
    can't under the law: at time 1, shut as the point means it was open at
    time 0, since a point shut as the point at time 0 has reopened. *)
Theorem e3_and_the_point_keeps_its_road_inside_itself : forall s,
  run rule_then 1 s = closed_is <-> s = open_both.
Proof. intros []; simpl; split; congruence. Qed.

(** The same world as one fixed rule on (clock, point), with a clock that
    runs both ways forever: nothing is ever lost, nothing comes from
    nowhere, the clock moves the same whichever road the point is on, and
    at no clock reading do two of the point's states land on one.  So no
    road is written outside: the forgetting the chapter found never
    happens.  It's paid for elsewhere: the point shut at time 0 reopens
    (e3_a_point_shut_before_time_one_reopens), and the clock's readings
    never repeat, which is endless room (e4 below). *)
Definition rule_at (t : Z) (s : latch_state) : latch_state :=
  if Z.eqb t 0 then swap_in s else s.

Definition clocked (x : Z * latch_state) : Z * latch_state :=
  let (t, s) := x in (Z.succ t, rule_at t s).

Theorem e3_the_clocked_world_loses_nothing :
  never_forgets clocked /\ nothing_from_nowhere clocked.
Proof.
  split.
  - intros [t s] [u v] H. simpl in H. injection H as Ht Hs.
    assert (t = u) by lia. subst u. f_equal.
    unfold rule_at in Hs. destruct (Z.eqb t 0); [destruct s, v; simpl in Hs; congruence | exact Hs].
  - intros [t s]. exists (Z.pred t, rule_at (Z.pred t) s). simpl. f_equal; [lia |].
    unfold rule_at. destruct (Z.eqb (Z.pred t) 0); [destruct s; reflexivity | reflexivity].
Qed.

Theorem e3_at_no_clock_reading_do_two_states_meet : forall t s s',
  snd (clocked (t, s)) = snd (clocked (t, s')) -> s = s'.
Proof.
  intros t s s' H. simpl in H. unfold rule_at in H.
  destruct (Z.eqb t 0); [destruct s, s'; simpl in H; congruence | exact H].
Qed.

Theorem e3_the_clock_moves_the_same_on_every_road : forall t s s',
  fst (clocked (t, s)) = fst (clocked (t, s')).
Proof. reflexivity. Qed.

Theorem e3_on_the_clocked_world_the_road_from_open_shuts_and_stays_shut : forall n,
  1 <= n -> iter clocked n (0%Z, open_both) = (Z.of_nat n, closed_is).
Proof.
  intros n Hn. destruct n as [| n]; [lia |]. induction n as [| n IH]; [reflexivity |].
  change (iter clocked (S (S n)) (0%Z, open_both)) with (clocked (iter clocked (S n) (0%Z, open_both))).
  rewrite IH by lia. simpl. unfold rule_at.
  replace (Z.eqb (Z.pos (Pos.of_succ_nat n)) 0) with false by reflexivity.
  f_equal. lia.
Qed.

(** * The trick needs a clock that never repeats *)

(** If the clock has finitely many readings and never forgets (so it goes
    round), the whole (clock, world) is finite, and by the road lemma no
    road from an open point shuts and stays shut, whatever the rules are,
    with no law asked of states the road never visits. *)
Theorem e4_with_a_clock_that_repeats_no_road_shuts_and_stays_shut :
  forall (C X : Type) (allC : list C) (allX : list X) (tick : C -> C) (G : C -> X -> X)
         (r : X -> latch_state),
  holds_every allC -> holds_every allX -> never_forgets tick -> (forall c, never_forgets (G c)) ->
  forall c0 x0, r x0 = open_both ->
  (forall i, 1 <= i ->
     r (snd (iter (fun cx : C * X => (tick (fst cx), G (fst cx) (snd cx))) i (c0, x0))) <> open_both) ->
  False.
Proof.
  intros C X allC allX tick G r HC HX Htick HG c0 x0 Hx0 Hsh.
  set (F := fun cx : C * X => (tick (fst cx), G (fst cx) (snd cx))).
  assert (HF : never_forgets F).
  { intros [c x] [d y] H. unfold F in H. simpl in H. injection H as Hc Hx.
    apply Htick in Hc. subst d. apply (HG c) in Hx. subst y. reflexivity. }
  apply (on_a_finite_world_a_road_cannot_shut_and_stay_shut (list_prod allC allX)
           (fun cx => r (snd cx)) F (c0, x0)).
  - apply prod_holds; assumption.
  - intros i j H. apply HF. exact H.
  - exact Hx0.
  - exact Hsh.
Qed.

(* ===================================================================== *)
(** (f) A world that can end: a step that may have no next state.
    [G x = None] means the world ends at x. *)


Section Partial.

Variable X : Type.
Variable G : X -> option X.

(** Never forgets, for a world that can end: no two states that go on land
    on one. *)
Definition pnever_forgets : Prop := forall x y z, G x = Some z -> G y = Some z -> x = y.

(** Count the end as a state of its own, one that stays the end. *)
Definition with_the_end (o : option X) : option X :=
  match o with None => None | Some x => G x end.

(** * Ending is a merge, once the end is counted *)

Theorem f1_counting_the_end_ending_is_forgetting :
  never_forgets with_the_end <-> (pnever_forgets /\ forall x, G x <> None).
Proof.
  split.
  - intro H. split.
    + intros x y z Hx Hy. assert (E : Some x = Some y) by (apply H; simpl; congruence).
      injection E. auto.
    + intros x Hx. assert (E : Some x = None) by (apply H; simpl; exact Hx). discriminate.
  - intros [Hnf Hne] [x |] [y |] E; simpl in E.
    + destruct (G x) as [z |] eqn:Ex; [| exfalso; exact (Hne x Ex)].
      f_equal. symmetry in E. exact (Hnf x y z Ex E).
    + exfalso. exact (Hne x E).
    + exfalso. exact (Hne y (eq_sym E)).
    + reflexivity.
Qed.

Fixpoint piter (n : nat) (x : X) : option X :=
  match n with
  | 0 => Some x
  | S n => match piter n x with Some y => G y | None => None end
  end.

Definition pnever_reopens (r : X -> latch_state) : Prop :=
  forall x z, r x <> open_both -> G x = Some z -> r z <> open_both.

Lemma piter_prefix : forall n x y, piter n x = Some y -> forall i, i <= n -> exists z, piter i x = Some z.
Proof.
  intros n x. induction n as [| n IH]; intros y H i Hi.
  - assert (i = 0) by lia. subst. exists x. reflexivity.
  - destruct (Nat.eq_dec i (S n)) as [-> | NE]; [exists y; exact H |].
    simpl in H. destruct (piter n x) as [w |] eqn:Ew; [| discriminate].
    apply (IH w eq_refl). lia.
Qed.

(** * In a finite world that can end, a shutting ends the world soon *)

(** Once the point shuts, the world ends within as many steps as there are
    shut states. *)
Theorem f5_in_a_finite_world_that_can_end_a_shutting_ends_it :
  forall (all : list X) (r : X -> latch_state),
  holds_every all -> pnever_forgets -> pnever_reopens r ->
  forall x0 x1, r x0 = open_both -> G x0 = Some x1 -> r x1 <> open_both ->
  piter (S (length (shut_list r all))) x0 = None.
Proof.
  intros all r Hall Hnf Hnr x0 x1 Hx0 Hg Hx1.
  set (N := length (shut_list r all)).
  destruct (piter (S N) x0) as [y |] eqn:Ey; [exfalso | reflexivity].
  set (f := fun i => match piter i x0 with Some z => z | None => x0 end).
  assert (Hf : forall i, i <= S N -> piter i x0 = Some (f i)).
  { intros i Hi. destruct (piter_prefix (S N) x0 y Ey i Hi) as [z Hz]. unfold f. rewrite Hz. reflexivity. }
  assert (Hstep : forall i, i < S N -> G (f i) = Some (f (S i))).
  { intros i Hi. pose proof (Hf (S i) Hi) as H. simpl in H. rewrite (Hf i ltac:(lia)) in H. exact H. }
  assert (H0 : f 0 = x0) by reflexivity.
  assert (Hsh : forall i, 1 <= i <= S N -> r (f i) <> open_both).
  { intros i [Hi1 Hi2]. destruct i as [| i]; [lia |]. induction i as [| i IH].
    - assert (E : f 1 = x1) by (pose proof (Hstep 0 ltac:(lia)) as H; rewrite H0, Hg in H; injection H; auto).
      rewrite E. exact Hx1.
    - apply (Hnr (f (S i))); [apply IH; lia | apply Hstep; lia]. }
  pose proof (a_road_that_never_merges_runs_out_of_shut_states all r f (S N) Hall
                ltac:(rewrite H0; exact Hx0) Hsh
                (fun i j Hi Hj E => Hnf (f i) (f j) (f (S i)) (Hstep i Hi)
                                       ltac:(rewrite E; exact (Hstep j Hj)))) as Hle.
  unfold N in Hle. lia.
Qed.

End Partial.

(** * The point alone in a world that can end *)

(** The lax rule: if a shut point goes on at all, it goes on as itself. *)
Definition obeys_or_ends (G : latch_state -> option latch_state) : Prop :=
  forall s z, s <> open_both -> G s = Some z -> z = s.

(** Going in and then ending: never forgets (nothing that goes on lands on
    one), obeys the lax rule, and shuts. *)
Definition shut_and_end (s : latch_state) : option latch_state :=
  match s with open_both => Some closed_is | closed_is => None | closed_isnt => Some closed_isnt end.

Theorem f2_alone_it_can_shut_for_free_if_the_world_ends :
  pnever_forgets latch_state shut_and_end /\ obeys_or_ends shut_and_end /\
  shut_and_end open_both = Some closed_is /\ shut_and_end closed_is = None.
Proof.
  split; [intros [] [] z Hx Hy; simpl in *; congruence |].
  split; [intros [] z Hs H; simpl in H; congruence |].
  split; reflexivity.
Qed.

(** But that is the only way: whatever it shuts into must end at once.
    The point is never seen shut and still there a step later. *)
Theorem f3_alone_what_it_shuts_into_ends_at_once : forall G : latch_state -> option latch_state,
  pnever_forgets latch_state G -> obeys_or_ends G ->
  forall z, G open_both = Some z -> z <> open_both -> G z = None.
Proof.
  intros G Hnf Hob z Hz Hzo. destruct (G z) as [w |] eqn:Ew; [exfalso | reflexivity].
  pose proof (Hob z w Hzo Ew) as Hw. subst w.
  apply Hzo. symmetry. exact (Hnf open_both z z Hz Ew).
Qed.

(** With the strict rule, a shut point goes on and stays as it is, ending
    can't help at all. *)
Theorem f4_if_a_shut_point_must_go_on_ending_does_not_help : forall G : latch_state -> option latch_state,
  pnever_forgets latch_state G -> (forall s, s <> open_both -> G s = Some s) ->
  forall z, G open_both = Some z -> z = open_both.
Proof.
  intros G Hnf Hst z Hz. destruct z; [reflexivity | |].
  - assert (Hs : G closed_is = Some closed_is) by (apply Hst; discriminate).
    pose proof (Hnf open_both closed_is closed_is Hz Hs). discriminate.
  - assert (Hs : G closed_isnt = Some closed_isnt) by (apply Hst; discriminate).
    pose proof (Hnf open_both closed_isnt closed_isnt Hz Hs). discriminate.
Qed.

(** Counting the end as a state, the shut-and-end world forgets: shut as
    the point and the end both land on the end. *)
Example f1_shut_and_end_forgets_once_the_end_is_counted :
  ~ never_forgets (with_the_end latch_state shut_and_end).
Proof.
  intro H. assert (E : Some closed_is = None) by (apply H; reflexivity). discriminate.
Qed.

(** The premises of f5 are met: the point alone in [shut_and_end] shuts at
    the first step and the world ends at the second, inside the bound of
    three (two shut states, plus one). *)
Example f5_the_bound_is_not_empty :
  piter latch_state shut_and_end 2 open_both = None /\ piter latch_state shut_and_end 1 open_both = Some closed_is.
Proof. split; reflexivity. Qed.

(* ===================================================================== *)
(** (g) The point keeping its own road inside itself. *)


(** * With one place and no parts, it can't *)

(** Two roads into the step: came in from open, or was already shut the way
    it lands.  For any move that obeys the rule and settles, the two roads
    have the same future at every later time. *)
Theorem g1_after_shutting_no_later_moment_tells_the_roads_apart :
  forall step, obeys step -> settles step ->
  step open_both <> open_both /\
  forall n, iter step (S n) open_both = iter step (S n) (step open_both).
Proof.
  intros step Hob Hset. split; [exact Hset |]. intro n.
  rewrite !iter_shift. rewrite (Hob (step open_both) Hset). reflexivity.
Qed.

(** So there is no way to read off the point's state whether it came in. *)
Theorem g2_no_reading_of_the_point_tells_whether_it_came_in :
  forall step, obeys step -> settles step ->
  ~ exists came_in : latch_state -> bool, forall s, came_in (step s) = true <-> s = open_both.
Proof.
  intros step Hob Hset [came_in H].
  pose proof (proj2 (H open_both) eq_refl) as Ho.
  rewrite <- (Hob (step open_both) Hset) in Ho.
  apply (proj1 (H (step open_both))) in Ho. apply Hset. exact Ho.
Qed.

(** The one place adds nothing: with the place as the point's inside, the
    world is the three ways to be again, and it never shuts. *)
Theorem g3_with_its_one_place_as_its_inside_it_still_never_shuts :
  forall G : latch_state * unit -> latch_state * unit,
  never_forgets G -> never_reopens fst G -> fst (G (open_both, tt)) = open_both.
Proof.
  intros G Hnf Hnr.
  apply (in_a_finite_world_that_never_forgets_the_point_never_shuts (list_prod all3 [tt]) fst G);
    [apply prod_holds; [exact all3_holds | intros []; left; reflexivity] | exact Hnf | exact Hnr | reflexivity].
Qed.

(** * Not parts, but finitely many parts, is what stops it *)

(** Give the point any finite inside at all, with any reading of its edge:
    the step never forgets and never reopens, so it never shuts.  The
    master theorem, stated for the point. *)
Theorem g4_with_any_finite_inside_it_still_never_shuts :
  forall (Q : Type) (all : list Q) (edge : Q -> latch_state) (step : Q -> Q),
  holds_every all -> never_forgets step -> never_reopens edge step ->
  forall q n, edge q = open_both -> edge (iter step n q) = open_both.
Proof.
  intros Q all edge step Hall Hnf Hnr q n Hq.
  exact (in_a_finite_world_that_never_forgets_the_point_stays_open all edge step Hall Hnf Hnr q n Hq).
Qed.

(** With an endless inside it can: an inside number that writes the road as
    a binary digit, the rule of result 5 of ch00_free_alone.v read as the
    point's own. *)
Definition keep_inside (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, n) => (closed_is, 2 * n + 1)
  | (closed_is, n) => (closed_is, 2 * n)
  | (closed_isnt, n) => (closed_isnt, n)
  end.

Theorem g5_with_an_endless_inside_it_shuts_and_keeps_its_road :
  never_forgets keep_inside /\ stays_shut_the_way fst keep_inside /\
  (forall n, fst (keep_inside (open_both, n)) = closed_is) /\
  (forall n, Nat.odd (snd (keep_inside (open_both, n))) = true) /\
  (forall n, Nat.odd (snd (keep_inside (closed_is, n))) = false).
Proof.
  split; [| split; [| split; [| split]]].
  - intros [s n] [t m] H. destruct s, t; simpl in H; injection H; intros;
      first [discriminate | f_equal; lia | exfalso; lia].
  - intros [s n] Hs. simpl in Hs. destruct s; [congruence | reflexivity | reflexivity].
  - reflexivity.
  - intro n. unfold keep_inside, snd. apply Nat.odd_spec. exists n. reflexivity.
  - intro n. unfold keep_inside, snd. rewrite <- Nat.negb_even, Nat.even_mul. reflexivity.
Qed.

(* ===================================================================== *)
(** (h) A world that moves by chance: the next reading of "several
    possible next states", with weights.

    A spread of chances over the three ways to be is a triple
    (open, shut as the point, shut as not the point).  Two readings of
    "nothing is ever lost" are tested:
      - one-to-one on spreads: two different spreads never step to one;
      - the even spread stays even: the chance version of every state
        having exactly one past.
    For a world with one next state on finitely many states both say the
    same as "never forgets and nothing from nowhere". *)

Open Scope Q_scope.

Definition spread : Type := (Q * Q * Q)%type.

(** The point under the rule: shut stays shut the way it shut, with
    certainty; open goes to open with chance p, to shut as the point with q,
    to shut as not the point with w. *)
Definition chance_step (p q w : Q) (d : spread) : spread :=
  match d with (o, i, n) => (o * p, o * q + i, o * w + n) end.

Definition same (d e : spread) : Prop :=
  match d, e with (o, i, n), (o', i', n') => o == o' /\ i == i' /\ n == n' end.

(** * One-to-one on spreads: the point shuts, with chance as near one as
    you like *)

Definition coin := chance_step (1#2) (1#2) 0.

Theorem h1_the_coin_is_one_to_one_on_spreads : forall d e : spread,
  same (coin d) (coin e) -> same d e.
Proof.
  intros [[o i] n] [[o' i'] n'] [H1 [H2 H3]]. simpl in *. split; [| split]; lra.
Qed.

Theorem h1_the_coin_keeps_shut_shut_and_loses_no_chance :
  same (coin (0, 1, 0)) (0, 1, 0) /\ same (coin (0, 0, 1)) (0, 0, 1) /\
  forall o i n, match coin (o, i, n) with (o', i', n') => o' + i' + n' == o + i + n end.
Proof.
  split; [simpl; split; [| split]; ring |]. split; [simpl; split; [| split]; ring |].
  intros o i n. simpl. ring.
Qed.

Fixpoint half (n : nat) : Q := match n with O => 1 | S n => half n * (1#2) end.
Fixpoint pow2 (n : nat) : Q := match n with O => 1 | S n => 2 * pow2 n end.
Fixpoint natq (n : nat) : Q := match n with O => 0 | S n => natq n + 1 end.

Lemma natq_nonneg : forall n, 0 <= natq n.
Proof. induction n as [| n IH]; simpl; lra. Qed.

Theorem h1_after_n_steps_it_is_still_open_with_chance_one_in_two_to_the_n :
  forall n, same (iter coin n (1, 0, 0)) (half n, 1 - half n, 0) /\
            half n * pow2 n == 1 /\ natq n + 1 <= pow2 n.
Proof.
  induction n as [| n [IH [IHp IHn]]].
  - simpl. split; [split; [| split]; ring | split; [ring | lra]].
  - split; [| split].
    + simpl iter. destruct (iter coin n (1, 0, 0)) as [[o i] w]. simpl in IH |- *.
      destruct IH as [Ho [Hi Hw]]. split; [| split]; lra.
    + simpl. setoid_replace (half n * (1 # 2) * (2 * pow2 n)) with (half n * pow2 n) by ring. exact IHp.
    + simpl. pose proof (natq_nonneg n). lra.
Qed.

(** But the even spread does not stay even: the chance version of a merge. *)
Theorem h1_the_coin_does_not_keep_the_even_spread_even :
  same (coin (1#3, 1#3, 1#3)) (1#6, 1#2, 1#3) /\ ~ same (coin (1#3, 1#3, 1#3)) (1#3, 1#3, 1#3).
Proof.
  split; [simpl; split; [| split]; ring |]. simpl. intros [H _]. lra.
Qed.

(** And on a single road it still lands two on one: open and shut as the
    point both have shut as the point as a possible next. *)
Theorem h1_on_a_single_road_open_and_shut_share_a_next :
  match coin (1, 0, 0) with (_, i, _) => 0 < i end /\
  match coin (0, 1, 0) with (_, i, _) => 0 < i end.
Proof. simpl. split; lra. Qed.

(** * The even spread stays even: then the point never moves *)

Theorem h2_if_the_even_spread_stays_even_the_point_never_shuts : forall p q w,
  same (chance_step p q w (1#3, 1#3, 1#3)) (1#3, 1#3, 1#3) -> p == 1 /\ q == 0 /\ w == 0.
Proof. intros p q w [H1 [H2 H3]]. split; [| split]; lra. Qed.

(** With shut allowed to switch sides: shut as the point goes to
    (0, u, 1 - u), shut as not the point to (0, v, 1 - v). *)
Definition chance_step_switching (p q w u v : Q) (d : spread) : spread :=
  match d with (o, i, n) => (o * p, o * q + i * u + n * v, o * w + i * (1 - u) + n * (1 - v)) end.

Theorem h2_switching_sides_the_even_spread_still_forbids_shutting : forall p q w u v,
  0 <= q -> 0 <= w -> p + q + w == 1 ->
  same (chance_step_switching p q w u v (1#3, 1#3, 1#3)) (1#3, 1#3, 1#3) -> q == 0 /\ w == 0.
Proof. intros p q w u v Hq Hw Hs [H1 [H2 H3]]. split; lra. Qed.

(** The coin is one-to-one on spreads but not onto: the spread "certainly
    open" has no past.  Ask that it have one (nothing comes from nowhere,
    on spreads) and the point never moves. *)
Theorem h4_if_certainly_open_has_a_past_the_point_never_shuts : forall p q w a b c,
  0 <= p -> 0 <= q -> 0 <= w -> p + q + w == 1 ->
  0 <= a -> 0 <= b -> 0 <= c -> a + b + c == 1 ->
  same (chance_step p q w (a, b, c)) (1, 0, 0) -> p == 1 /\ q == 0 /\ w == 0.
Proof.
  intros p q w a b c Hp Hq Hw Hs Ha Hb Hc Habc [H1 [H2 H3]].
  assert (Haq : 0 <= a * q) by nra. assert (Haw : 0 <= a * w) by nra.
  assert (Hb0 : b == 0) by lra. assert (Hc0 : c == 0) by lra.
  assert (Ha1 : a == 1) by lra.
  assert (Hq0 : q == 0). { rewrite Ha1 in H2. lra. }
  assert (Hw0 : w == 0). { rewrite Ha1 in H3. lra. }
  split; [| split]; lra.
Qed.

Theorem h4_the_coin_leaves_certainly_open_without_a_past : forall a b c,
  0 <= a -> 0 <= b -> 0 <= c -> a + b + c == 1 -> ~ same (coin (a, b, c)) (1, 0, 0).
Proof. intros a b c Ha Hb Hc Hs [H1 _]. simpl in H1. lra. Qed.

(** * Any finite world whose even spread stays even: no chance of shutting *)

Section FiniteChance.

Variable X : Type.
Variable all : list X.
Variable r : X -> latch_state.
Variable M : X -> X -> Q.   (** M x y: the chance that x goes to y *)

Fixpoint qsum {A : Type} (f : A -> Q) (l : list A) : Q :=
  match l with [] => 0 | a :: l => f a + qsum f l end.

Lemma qsum_ext : forall {A} (f g : A -> Q) l, (forall a, In a l -> f a == g a) -> qsum f l == qsum g l.
Proof.
  intros A f g l. induction l as [| a l IH]; intro H; simpl; [reflexivity |].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity | intros b Hb; apply H; right; exact Hb].
Qed.

Lemma qsum_plus : forall {A} (f g : A -> Q) l, qsum (fun a => f a + g a) l == qsum f l + qsum g l.
Proof. intros A f g l. induction l as [| a l IH]; simpl; [ring | rewrite IH; ring]. Qed.

Lemma qsum_zero : forall {A} (l : list A), qsum (fun _ => 0) l == 0.
Proof. intros A l. induction l as [| a l IH]; simpl; [reflexivity | rewrite IH; ring]. Qed.

Lemma qsum_swap : forall (l1 l2 : list X) (F : X -> X -> Q),
  qsum (fun y => qsum (fun x => F x y) l1) l2 == qsum (fun x => qsum (fun y => F x y) l2) l1.
Proof.
  intros l1 l2 F. induction l2 as [| y l2 IH]; simpl.
  - symmetry. apply qsum_zero.
  - rewrite IH. symmetry. apply (qsum_plus (fun x => F x y) (fun x => qsum (fun y0 => F x y0) l2)).
Qed.

Lemma qsum_split : forall (f : X -> Q) (b : X -> bool) l,
  qsum f l == qsum f (filter b l) + qsum f (filter (fun x => negb (b x)) l).
Proof.
  intros f b l. induction l as [| a l IH]; simpl; [ring |].
  destruct (b a); simpl; rewrite IH; ring.
Qed.

Lemma qsum_nonneg : forall {A} (f : A -> Q) l, (forall a, In a l -> 0 <= f a) -> 0 <= qsum f l.
Proof.
  intros A f l. induction l as [| a l IH]; intro H; simpl; [lra |].
  assert (0 <= f a) by (apply H; left; reflexivity).
  assert (0 <= qsum f l) by (apply IH; intros b Hb; apply H; right; exact Hb). lra.
Qed.

Lemma qsum_nonneg_zero : forall {A} (f : A -> Q) l, (forall a, In a l -> 0 <= f a) ->
  qsum f l == 0 -> forall a, In a l -> f a == 0.
Proof.
  intros A f l. induction l as [| a l IH]; intros Hn Hz b Hb; [destruct Hb |]. simpl in Hz.
  assert (Ha : 0 <= f a) by (apply Hn; left; reflexivity).
  assert (Hl : 0 <= qsum f l) by (apply qsum_nonneg; intros c Hc; apply Hn; right; exact Hc).
  destruct Hb as [<- | Hb]; [lra |].
  apply IH; [intros c Hc; apply Hn; right; exact Hc | lra | exact Hb].
Qed.

(** The list should hold each state once for the sums to be chances; the
    proof needs only that it holds every state. *)
Hypothesis all_every : holds_every all.
Hypothesis chances : forall x y, 0 <= M x y.
Hypothesis rows : forall x, qsum (M x) all == 1.
(** The even spread stays even: every state receives, in all, chance one. *)
Hypothesis even_stays_even : forall y, qsum (fun x => M x y) all == 1.
(** A shut point never reopens. *)
Hypothesis never_reopens_by_chance : forall x y, r x <> open_both -> r y = open_both -> M x y == 0.

Theorem h3_if_the_even_spread_stays_even_no_open_state_has_any_chance_to_shut :
  forall x y, r x = open_both -> r y <> open_both -> M x y == 0.
Proof.
  intros x y Hx Hy.
  set (b := fun z => shutb (r z)).
  set (Sh := filter b all). set (Op := filter (fun z => negb (b z)) all).
  set (g := fun z => qsum (M z) Sh).
  assert (HA : qsum (fun y0 => qsum (fun x0 => M x0 y0) all) Sh == qsum (fun _ => 1) Sh)
    by (apply qsum_ext; intros a _; apply even_stays_even).
  pose proof (qsum_swap all Sh M) as HB.
  pose proof (qsum_split g b all) as HC.
  assert (Hg1 : forall z, In z Sh -> g z == 1).
  { intros z Hz. unfold Sh in Hz. apply filter_In in Hz. destruct Hz as [_ Hz].
    unfold b in Hz. apply shutb_true in Hz.
    pose proof (qsum_split (M z) b all) as Hs. fold Sh in Hs.
    assert (H0 : qsum (M z) (filter (fun w => negb (b w)) all) == 0).
    { rewrite (qsum_ext (M z) (fun _ => 0)); [apply qsum_zero |].
      intros w Hw. apply filter_In in Hw. destruct Hw as [_ Hw]. unfold b in Hw.
      apply never_reopens_by_chance; [exact Hz |]. destruct (r w); [reflexivity | discriminate | discriminate]. }
    unfold g. pose proof (rows z). lra. }
  assert (HD : qsum g Sh == qsum (fun _ => 1) Sh) by (apply qsum_ext; exact Hg1).
  assert (HB' : qsum g all == qsum (fun _ => 1) Sh).
  { unfold g. rewrite <- HA. symmetry. exact HB. }
  assert (HE : qsum g Op == 0).
  { fold Sh Op in HC. lra. }
  assert (Hgx : g x == 0).
  { apply (qsum_nonneg_zero g Op); [intros a _; apply qsum_nonneg; intros c _; apply chances | exact HE |].
    unfold Op. apply filter_In. split; [apply all_every | unfold b; rewrite Hx; reflexivity]. }
  apply (qsum_nonneg_zero (M x) Sh); [intros a _; apply chances | exact Hgx |].
  unfold Sh. apply filter_In. split; [apply all_every | unfold b; apply shutb_true; exact Hy].
Qed.

End FiniteChance.

Close Scope Q_scope.

(* ===================================================================== *)
(** (i) Which road pays.  Result 3 of ch00_free_alone.v says the outside ends up different on
    the two roads (came in from open; was already shut).  It does not say
    the outside changes on the road where the point shuts.  These test that
    gap in the words. *)


(** * The shutting step itself can leave everything else as it was *)

(** On the conveyor (nothing lost, nothing from nowhere, the rule kept on
    every state) the step that shuts the point leaves the outside at 0; it
    is the point that was already shut whose outside moves. *)
Theorem i1_on_the_conveyor_the_shutting_step_leaves_the_outside_as_it_was :
  conveyor (open_both, 0) = (closed_is, 0) /\ conveyor (closed_is, 0) = (closed_is, 1).
Proof. split; reflexivity. Qed.

(** And with the outside picking the way, the point can shut from every
    outside state with the outside untouched.  The way it shuts is copied
    from the outside's last binary digit; a point already shut moves its
    outside so that its way and that digit disagree. *)
Definition copy_in (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, e) => (pick e, e)
  | (closed_is, e) => (closed_is, 2 * e + 1)
  | (closed_isnt, e) => (closed_isnt, 2 * e)
  end.

Lemma pick_double : forall e, pick (2 * e) = closed_is.
Proof. intro e. unfold pick. rewrite Nat.even_mul. reflexivity. Qed.

Lemma pick_double_plus_one : forall e, pick (2 * e + 1) = closed_isnt.
Proof.
  intro e. unfold pick. rewrite Nat.even_add, Nat.even_mul. reflexivity.
Qed.

Theorem i2_copying_its_way_from_the_outside_it_shuts_with_the_outside_untouched :
  never_forgets copy_in /\ stays_shut_the_way fst copy_in /\
  forall e, fst (copy_in (open_both, e)) <> open_both /\ snd (copy_in (open_both, e)) = e.
Proof.
  split; [| split].
  - intros [s n] [t m] H. destruct s, t; cbv beta iota delta [copy_in] in H; try discriminate;
      pose proof (f_equal fst H) as H1; pose proof (f_equal snd H) as H2; cbn [fst snd] in H1, H2.
    + subst. reflexivity.
    + subst n. rewrite pick_double_plus_one in H1. discriminate.
    + subst n. rewrite pick_double in H1. discriminate.
    + subst m. rewrite pick_double_plus_one in H1. discriminate.
    + f_equal. lia.
    + subst m. rewrite pick_double in H1. discriminate.
    + f_equal. lia.
  - intros [s n] Hs. simpl in Hs. destruct s; [congruence | reflexivity | reflexivity].
  - intro e. simpl. split; [unfold pick; destruct (Nat.even e); discriminate | reflexivity].
Qed.

(** Where the road went: after the step, the point came in exactly when its
    way agrees with the outside's last digit. *)
Theorem i2_the_road_is_kept_in_the_agreement_of_the_way_with_the_outside :
  forall x, fst x = open_both <-> fst (copy_in x) = pick (snd (copy_in x)).
Proof.
  intros [s e]. destruct s; cbv beta iota delta [copy_in] ; cbn [fst snd].
  - split; reflexivity.
  - rewrite pick_double_plus_one. split; discriminate.
  - rewrite pick_double. split; discriminate.
Qed.

(** Neither part alone keeps it: the point's state after is the same on the
    two roads from outside 0, and the outside after is the same on the
    roads from (open, 1) and (shut as the point, 0). *)
Theorem i2_neither_the_point_nor_the_outside_alone_keeps_the_road :
  fst (copy_in (open_both, 0)) = fst (copy_in (closed_is, 0)) /\
  snd (copy_in (open_both, 1)) = snd (copy_in (closed_is, 0)).
Proof. split; reflexivity. Qed.

(** * What is forced *)

Section Forced.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.

(** If the shutting step leaves the outside untouched, the road where the
    point was already shut, and stays shut, must move the outside. *)
Theorem i3_if_shutting_leaves_the_outside_untouched_the_road_already_shut_moves_it :
  never_forgets G -> stays_shut_the_way fst G ->
  forall e, fst (G (open_both, e)) <> open_both -> snd (G (open_both, e)) = e ->
  snd (G (fst (G (open_both, e)), e)) <> e.
Proof.
  intros Hnf Hlaw e Hsh Hun.
  destruct (b1_wherever_it_shuts_the_outside_keeps_the_road E G Hnf Hlaw e Hsh) as [_ H].
  rewrite Hun in H. intro E'. apply H. symmetry. exact E'.
Qed.

(** With one way of shutting (the move of going in, whatever the outside),
    the outside after the step tells the road by itself, across every pair
    of outside states. *)
Theorem i4_with_one_way_of_shutting_the_outside_alone_tells_the_road :
  forall z, z <> open_both -> never_forgets G -> stays_shut_the_way fst G ->
  (forall e, fst (G (open_both, e)) = z) ->
  forall e e', snd (G (open_both, e)) <> snd (G (z, e')).
Proof.
  intros z Hz Hnf Hlaw Hmv e e' Hs.
  assert (Hz' : fst (G (z, e')) = z) by (apply (Hlaw (z, e')); exact Hz).
  assert (H : G (open_both, e) = G (z, e')).
  { destruct (G (open_both, e)) as [a b] eqn:Ea, (G (z, e')) as [c d] eqn:Eb.
    pose proof (Hmv e) as Hm. rewrite Ea in Hm. simpl in Hm, Hz', Hs. subst. reflexivity. }
  apply Hnf in H. injection H. intros _ Hoz. apply Hz. symmetry. exact Hoz.
Qed.

(** So with one way of shutting, not every shutting step can leave the
    outside untouched. *)
Corollary i4_with_one_way_of_shutting_some_shutting_step_moves_the_outside :
  forall z (e0 : E), z <> open_both -> never_forgets G -> stays_shut_the_way fst G ->
  (forall e, fst (G (open_both, e)) = z) ->
  ~ (forall e, snd (G (open_both, e)) = e).
Proof.
  intros z e0 Hz Hnf Hlaw Hmv Hun.
  set (e1 := snd (G (z, e0))).
  apply (i4_with_one_way_of_shutting_the_outside_alone_tells_the_road z Hz Hnf Hlaw Hmv e1 e0).
  rewrite Hun. reflexivity.
Qed.

End Forced.

(* ===================================================================== *)
(** (j) A world whose set of states may change from step to step: one step
    from a world X into a world Y, both finite, each read into the three
    ways to be.  This is the room counted: every shutting costs one more
    shut state for the world to be in. *)


Lemma filter_orb_length : forall {A : Type} (p q : A -> bool) (l : list A),
  length (filter (fun a => p a || q a) l) =
  length (filter p l) + length (filter (fun a => negb (p a) && q a) l).
Proof.
  intros A p q l. induction l as [| a l IH]; simpl; [reflexivity |].
  destruct (p a), (q a); simpl; rewrite IH; lia.
Qed.

(** One step that never forgets, from a finite world into a finite world,
    and never reopens a shut point: the shut states of Y are at least the
    shut states of X plus the open states of X that shut. *)
Theorem j1_every_shutting_costs_one_more_shut_state :
  forall (X Y : Type) (allX : list X) (allY : list Y)
         (rX : X -> latch_state) (rY : Y -> latch_state) (G : X -> Y),
  NoDup allX -> holds_every allY ->
  (forall x x', G x = G x' -> x = x') ->
  (forall x, rX x <> open_both -> rY (G x) <> open_both) ->
  length (shut_list rX allX) +
  length (filter (fun x => negb (shutb (rX x)) && shutb (rY (G x))) allX)
  <= length (shut_list rY allY).
Proof.
  intros X Y allX allY rX rY G Hnd Hall Hinj Hnr.
  set (l := filter (fun x => shutb (rX x) || shutb (rY (G x))) allX).
  assert (Hlen : length l = length (shut_list rX allX) +
                 length (filter (fun x => negb (shutb (rX x)) && shutb (rY (G x))) allX))
    by (unfold l, shut_list; apply filter_orb_length).
  rewrite <- Hlen.
  assert (Hnd' : NoDup (map G l)) by (apply NoDup_map_inj; [exact Hinj | apply NoDup_filter; exact Hnd]).
  assert (Hinc : incl (map G l) (shut_list rY allY)).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [<- Hx]].
    unfold l in Hx. apply filter_In in Hx. destruct Hx as [_ Hx].
    apply in_shut_list; [exact Hall |].
    apply orb_true_iff in Hx. destruct Hx as [Hx | Hx]; apply shutb_true in Hx;
      [apply Hnr; exact Hx | exact Hx]. }
  pose proof (NoDup_incl_length Hnd' Hinc) as H. rewrite map_length in H. exact H.
Qed.

(** So a world that keeps its states (Y = X, read the same way) has no room
    for a single shutting: the master theorem again, now as a count. *)
Corollary j2_a_world_that_keeps_its_states_has_no_room_for_one_shutting :
  forall (X : Type) (all : list X) (r : X -> latch_state) (G : X -> X),
  NoDup all -> holds_every all -> never_forgets G -> never_reopens r G ->
  filter (fun x => negb (shutb (r x)) && shutb (r (G x))) all = [].
Proof.
  intros X all r G Hnd Hall Hnf Hnr.
  pose proof (j1_every_shutting_costs_one_more_shut_state X X all all r r G Hnd Hall Hnf Hnr) as H.
  destruct (filter _ all); [reflexivity | simpl in H; lia].
Qed.

(** The count is met with equality: the point alone steps into a world
    with one more shut state, one-to-one and onto, and shuts.  The new world
    has two states that both read "shut as the point": the point has gained
    a part, which a point does not have. *)
Inductive after := a_came_in | a_was_shut | a_isnt.
Definition read_after (a : after) : latch_state :=
  match a with a_came_in | a_was_shut => closed_is | a_isnt => closed_isnt end.
Definition into_more_room (s : latch_state) : after :=
  match s with open_both => a_came_in | closed_is => a_was_shut | closed_isnt => a_isnt end.

Example j3_one_new_shut_state_is_enough_for_one_shutting :
  (forall s s', into_more_room s = into_more_room s' -> s = s') /\
  (forall a, exists s, into_more_room s = a) /\
  (forall s, s <> open_both -> read_after (into_more_room s) = s) /\
  read_after (into_more_room open_both) = closed_is /\
  length (shut_list (fun s => s) all3) = 2 /\
  length (shut_list read_after [a_came_in; a_was_shut; a_isnt]) = 3.
Proof.
  split; [intros [] [] H; simpl in H; congruence |].
  split; [intros []; [exists open_both | exists closed_is | exists closed_isnt]; reflexivity |].
  split; [intros [] H; simpl; congruence |].
  split; [reflexivity | split; reflexivity].
Qed.

(** * Every result, checked *)
Print Assumptions shutb_true.
Print Assumptions law_never_reopens.
Print Assumptions iter_shift.
Print Assumptions iter_add.
Print Assumptions in_shut_list.
Print Assumptions shut_list_shut.
Print Assumptions NoDup_map_inj.
Print Assumptions pairwise_NoDup.
Print Assumptions the_road_after_shutting_never_repeats.
Print Assumptions a_road_that_never_merges_runs_out_of_shut_states.
Print Assumptions in_a_finite_world_that_never_forgets_the_point_never_shuts.
Print Assumptions in_a_finite_world_that_never_forgets_the_point_stays_open.
Print Assumptions on_a_finite_world_a_road_cannot_shut_and_stay_shut.
Print Assumptions all3_holds.
Print Assumptions all3_nodup.
Print Assumptions prod_holds.
Print Assumptions iter_never_reopens.
Print Assumptions iter_cancel.
Print Assumptions a2_alone_it_never_shuts.
Print Assumptions a3_the_forgotten_road_is_kept_outside.
Print Assumptions a4_a_finite_outside_never_lets_it_shut.
Print Assumptions a5_keep_makes_open_points_from_nowhere.
Print Assumptions a6_with_every_state_having_a_past_going_in_everywhere_is_impossible.
Print Assumptions a7_the_conveyor_loses_nothing.
Print Assumptions a7_the_conveyor_obeys_the_rule.
Print Assumptions conveyor_open_counts_down.
Print Assumptions a7_on_the_conveyor_every_open_point_shuts.
Print Assumptions a7_the_conveyor_merges_at_the_front_and_the_outside_keeps_it.
Print Assumptions a8_when_nothing_is_lost_a_shutting_has_an_endless_line_behind_it.
Print Assumptions a8_the_line_is_endless.
Print Assumptions a8_the_conveyor_is_such_a_world.
Print Assumptions a9_after_shutting_the_road_never_comes_back.
Print Assumptions b1_wherever_it_shuts_the_outside_keeps_the_road.
Print Assumptions b2_a_finite_outside_never_lets_it_shut_however_it_picks.
Print Assumptions b3_the_outside_can_pick_and_nothing_is_lost.
Print Assumptions c1_alone_switching_sides_it_still_never_shuts.
Print Assumptions c2_wherever_it_shuts_two_roads_meet_and_the_outside_keeps_them.
Print Assumptions c3_switching_sides_the_point_can_keep_whether_it_came_in_for_one_step.
Print Assumptions possible_nexts_listed.
Print Assumptions Forall2_in_right.
Print Assumptions Forall2_NoDup.
Print Assumptions no_shut_state_is_reached_from_an_open_one_alone.
Print Assumptions d2_in_a_finite_world_with_forks_the_point_cannot_even_possibly_shut.
Print Assumptions d1_alone_with_forks_it_cannot_even_possibly_shut.
Print Assumptions d3_sharing_no_next_is_the_stronger_reading.
Print Assumptions private_nexts_mean_sets_never_forget.
Print Assumptions d3_the_weaker_reading_allows_a_shared_next.
Print Assumptions forallb_false_witness.
Print Assumptions existsb_false_all.
Print Assumptions sets_never_forget_gives_private_nexts.
Print Assumptions d5_in_a_finite_world_the_weaker_reading_still_never_lets_it_possibly_shut.
Print Assumptions d5_in_a_finite_world_the_two_readings_agree.
Print Assumptions d4_alone_the_weaker_reading_never_lets_it_possibly_shut.
Print Assumptions e1_alone_a_changing_rule_never_shuts_it.
Print Assumptions e2_in_a_finite_world_a_changing_rule_never_shuts_it.
Print Assumptions e3_each_rule_loses_nothing.
Print Assumptions e3_the_road_from_open_shuts_and_stays_shut_the_way_it_shut.
Print Assumptions e3_a_point_shut_before_time_one_reopens.
Print Assumptions e3_and_the_point_keeps_its_road_inside_itself.
Print Assumptions e3_the_clocked_world_loses_nothing.
Print Assumptions e3_at_no_clock_reading_do_two_states_meet.
Print Assumptions e3_the_clock_moves_the_same_on_every_road.
Print Assumptions e3_on_the_clocked_world_the_road_from_open_shuts_and_stays_shut.
Print Assumptions e4_with_a_clock_that_repeats_no_road_shuts_and_stays_shut.
Print Assumptions f1_counting_the_end_ending_is_forgetting.
Print Assumptions piter_prefix.
Print Assumptions f5_in_a_finite_world_that_can_end_a_shutting_ends_it.
Print Assumptions f2_alone_it_can_shut_for_free_if_the_world_ends.
Print Assumptions f3_alone_what_it_shuts_into_ends_at_once.
Print Assumptions f4_if_a_shut_point_must_go_on_ending_does_not_help.
Print Assumptions f1_shut_and_end_forgets_once_the_end_is_counted.
Print Assumptions f5_the_bound_is_not_empty.
Print Assumptions g1_after_shutting_no_later_moment_tells_the_roads_apart.
Print Assumptions g2_no_reading_of_the_point_tells_whether_it_came_in.
Print Assumptions g3_with_its_one_place_as_its_inside_it_still_never_shuts.
Print Assumptions g4_with_any_finite_inside_it_still_never_shuts.
Print Assumptions g5_with_an_endless_inside_it_shuts_and_keeps_its_road.
Print Assumptions h1_the_coin_is_one_to_one_on_spreads.
Print Assumptions h1_the_coin_keeps_shut_shut_and_loses_no_chance.
Print Assumptions natq_nonneg.
Print Assumptions h1_after_n_steps_it_is_still_open_with_chance_one_in_two_to_the_n.
Print Assumptions h1_the_coin_does_not_keep_the_even_spread_even.
Print Assumptions h1_on_a_single_road_open_and_shut_share_a_next.
Print Assumptions h2_if_the_even_spread_stays_even_the_point_never_shuts.
Print Assumptions h2_switching_sides_the_even_spread_still_forbids_shutting.
Print Assumptions h4_if_certainly_open_has_a_past_the_point_never_shuts.
Print Assumptions h4_the_coin_leaves_certainly_open_without_a_past.
Print Assumptions qsum_ext.
Print Assumptions qsum_plus.
Print Assumptions qsum_zero.
Print Assumptions qsum_swap.
Print Assumptions qsum_split.
Print Assumptions qsum_nonneg.
Print Assumptions qsum_nonneg_zero.
Print Assumptions h3_if_the_even_spread_stays_even_no_open_state_has_any_chance_to_shut.
Print Assumptions i1_on_the_conveyor_the_shutting_step_leaves_the_outside_as_it_was.
Print Assumptions pick_double.
Print Assumptions pick_double_plus_one.
Print Assumptions i2_copying_its_way_from_the_outside_it_shuts_with_the_outside_untouched.
Print Assumptions i2_the_road_is_kept_in_the_agreement_of_the_way_with_the_outside.
Print Assumptions i2_neither_the_point_nor_the_outside_alone_keeps_the_road.
Print Assumptions i3_if_shutting_leaves_the_outside_untouched_the_road_already_shut_moves_it.
Print Assumptions i4_with_one_way_of_shutting_the_outside_alone_tells_the_road.
Print Assumptions i4_with_one_way_of_shutting_some_shutting_step_moves_the_outside.
Print Assumptions filter_orb_length.
Print Assumptions j1_every_shutting_costs_one_more_shut_state.
Print Assumptions j2_a_world_that_keeps_its_states_has_no_room_for_one_shutting.
Print Assumptions j3_one_new_shut_state_is_enough_for_one_shutting.
