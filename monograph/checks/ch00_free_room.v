(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be, its two moves and going in
   (latch_state, closing, close) are restated word for word from
   ch00_the_point.v.  The eight-state machine of chapter twenty-one (Slot,
   next_slot, FState, FInstr, fstep, fcost, all_fstates) is restated word
   for word from coq/kernel/nfi/FiniteCertMachine.v; only its equality
   test, fstate_eq here, is written out differently. *)
(** How much it costs: the point's shutting, priced in room, exactly.

    Taken as given, and stated below as definitions: never forgetting, no
    two states landing on one ([never_forgets], [one_to_one]), and never
    forgetting on the states in play only ([never_forgets_on]); the rule
    carried into the whole, that once shut the point stays shut the way it
    shut whatever the outside is doing ([stays_shut]); and moving like going
    in whatever the outside is doing ([moves_like_going_in]).  A whole is the
    point and an outside stepping together, a map on (point, outside) pairs.

    Part one.  Both roads: how much room.
      a_pile_lands_on_as_many_outside_states_as_it_had
                                states in play that all land with the part
                                in one place, by a whole that never forgets
                                on them, land on as many different outside
                                states as there were of them.
      k_ways_need_k_times_the_room
                                k ways of a part landing on one, from every
                                outside state in a list E0, land the outside
                                on k times |E0| different states.
      shutting_both_roads_doubles_the_outside
                                the point shut from both roads, open and the
                                matching shut, from every outside state in
                                E0, by a whole that never forgets on those
                                states: the outside lands on exactly 2 |E0|
                                different states.  One bit, no less and no
                                more.
      the_outside_needs_twice_the_room
                                so any room holding where it lands has at
                                least 2 |E0| places.
      a_whole_that_never_forgets_doubles_the_outside
                                the same for a whole that never forgets and
                                moves the point like going in.
      one_more_digit_for_the_worst
                                with the outside a number and E0 the first M
                                numbers, some road lands at 2M - 1 or more.
      the_outside_grows_by_exactly_what_it_did_not_hold
                                in general, take any states in play that
                                the move shuts, drawn from the two roads
                                over the outside states B.  The outside
                                after holds exactly as many states as were
                                in play, between |B| and 2 |B|.  It's 2 |B|
                                exactly when every outside state in B comes
                                with both roads, and |B| exactly when the
                                outside already told the states in play
                                apart.
      keep_never_forgets_and_moves_like_going_in,
      keep_fills_exactly_twice_the_room, keep_needs_exactly_one_more_digit
                                the keep rule meets the bound: from the
                                first M numbers it lands on exactly the
                                first 2M, and its worst landing is exactly
                                2M - 1.
      when_the_outside_already_holds_the_road_it_needs_no_new_room
                                from (open, 0) and (shut, 1), keep lands on
                                outside 1 and 2: two outside states before,
                                two after.
      room_factor_is_the_biggest_pile
                                for any move on a finite part, a whole that
                                never forgets carries it with the outside's
                                number growing by at most a factor r exactly
                                when no pile of the move has more than r
                                ways in it.
      digits_are_the_halvings_of_the_biggest_pile
                                in binary digits, the outside's number can
                                grow by d digits a move exactly when no pile
                                has more than 2^d ways.
      going_in_needs_factor_two going in needs a factor of two, and two is
                                enough: one binary digit.
      the_price_is_the_least_digits_of_room
                                on the eight-state machine of chapter
                                twenty-one, each move's price (stamp 1, jump
                                2, next 0) is exactly the least number of
                                binary digits the outside must grow by.
      and_gate_needs_factor_three, and_gate_digits
                                an AND gate needs a factor of exactly
                                three, and in whole binary digits it needs
                                two.

    Part two.  The known start.
      alone_a_known_open_point_shuts_for_nothing_if_shut_may_reopen
                                swapping open and shut as the point never
                                forgets and shuts a known open point alone,
                                and it sends the shut point back to open.
      alone_the_move_that_shuts_does_not_keep_it_shut
                                alone, a move that never forgets and shuts
                                the open point doesn't keep the shut state
                                it lands on.
      picked_from_outside_it_shuts_for_good_for_nothing
                                moves picked by the time (swap at time 0,
                                then stand still) each never forget, and the
                                run from open is shut from time 1 on.  No
                                outside is counted, but whatever picks the
                                moves knows the time, and that clock is an
                                outside nobody counted.  Counted, it's an
                                endless outside (ch00_free_trilemma.v), a
                                finite clock can't do it
                                (ch00_free_loopholes.v), and the swap at
                                time 0 reopens a point already shut.
      a_finite_room_that_loses_nothing_never_shuts_from_any_start
                                if the shut point's outside stays in a
                                finite room, the whole never forgets on the
                                states in play, and the shut point stays
                                shut, open never lands on shut, not even
                                once from one known outside state.
      a_finite_world_that_loses_nothing_never_shuts_from_any_start
                                with a finite outside, the whole outside is
                                that room.
      twice_the_room_is_enough_in_a_finite_world_if_it_reopens_elsewhere
                                on outside numbers below 2M, a rule that
                                stays in the room and never forgets there
                                shuts both roads from every number below M,
                                and, as the theorem above forces, it reopens
                                the point, at M.
      a_known_start_needs_exactly_a_spare_room_outside
                                for an outside whose states can be told
                                apart, a whole that never forgets, keeps
                                shut shut whatever the outside does, and
                                shuts one known start exists exactly when
                                the outside has a one-to-one move that
                                misses some outside state.
      no_finite_outside_has_a_spare_room
                                and no finite outside has one.
      going_in_from_every_outside_needs_room_for_two_of_it
                                going in for every outside state, by a
                                whole that never forgets, is possible
                                exactly when the outside holds two copies of
                                itself one to one.
      a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick,
      T_ticks_need_T_outside_states
                                along a run from a known open start that
                                one rule keeps shut for T ticks, never
                                forgetting along the run, the outside is in
                                a different state at every tick, so T ticks
                                need T outside states.
      a_finite_outside_buys_at_most_its_size_in_ticks
                                an outside held by a list of N entries buys
                                a known start at most N ticks of shut.
      counter_never_forgets_and_keeps_shut,
      the_shutting_step_itself_can_leave_the_outside_alone,
      the_counter_takes_exactly_one_fresh_state_a_tick,
      the_counter_shuts_both_roads_from_one_outside_state
                                the counter never forgets, keeps shut shut
                                whatever the outside does, leaves the
                                outside as it was on the step that shuts,
                                takes exactly one fresh outside state a tick
                                after, and shuts both roads from outside 0.
      the_cycle_stays_in_its_room_and_never_forgets_there,
      the_cycle_keeps_a_known_start_shut_exactly_N_ticks,
      run_stays_in_the_room,
      a_room_of_N_numbers_buys_a_known_shut_exactly_N_ticks
                                N outside numbers buy a known start exactly
                                N ticks of shut: never more, and the cycle
                                reaches N and then reopens.

    Part three.  When every state also has a past.
      with_every_state_having_a_past_only_onto_moves_are_carried
                                a whole in which every state has a past can
                                only carry a move that lands on every part
                                state.
      with_every_state_having_a_past_going_in_everywhere_is_impossible
                                so going in can't be carried for every
                                outside state, whatever room the outside
                                has.
      the_counter_is_reversible every state has a past under the counter.
      split_shift_is_reversible_and_exact
                                a rule that never forgets, gives every state
                                a past, keeps shut shut, and lands both
                                roads from the first M numbers on exactly
                                the first 2M.
      run_from_open_stays_shut,
      a_known_open_start_that_shuts_was_open_forever_before
                                with shut staying shut, every past of a
                                known open start that shuts is open, and no
                                two are the same.  Never forgetting isn't
                                used.
      the_counter_counts_down_to_the_shutting
                                the counter's past of (open, 0) counts down
                                to 0.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import List Arith Lia Bool PeanoNat.
Import ListNotations.

(** * The point *)

Inductive latch_state : Type := open_both | closed_is | closed_isnt.
Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

(** The shut state going in lands on. *)
Definition shut (c : closing) : latch_state := close open_both c.

Lemma shut_not_open : forall c, shut c <> open_both.
Proof. intros []; discriminate. Qed.

Definition is_shut_by (s : latch_state) (c : closing) : bool :=
  match s, c with
  | closed_is, close_is => true
  | closed_isnt, close_isnt => true
  | _, _ => false
  end.

Definition latch_eq (a b : latch_state) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

(** * Never forgetting *)

Definition one_to_one {X Y : Type} (f : X -> Y) : Prop :=
  forall x y, f x = f y -> x = y.

Definition never_forgets {X : Type} (f : X -> X) : Prop := one_to_one f.

(** Never forgets on the states in play: a weaker demand than never
    forgetting everywhere. *)
Definition never_forgets_on {X Y : Type} (D : list X) (f : X -> Y) : Prop :=
  forall x y, In x D -> In y D -> f x = f y -> x = y.

Lemma never_forgets_everywhere_on : forall {X} (f : X -> X) D,
  never_forgets f -> never_forgets_on D f.
Proof. intros X f D H x y _ _. apply H. Qed.

(** The point's rule, carried into the whole: once shut, the point stays
    shut the way it shut, whatever the outside is doing. *)
Definition stays_shut {E : Type} (G : latch_state * E -> latch_state * E) : Prop :=
  forall s e, s <> open_both -> fst (G (s, e)) = s.

(** The point moves like going in, whatever the outside is doing. *)
Definition moves_like_going_in {E : Type} (G : latch_state * E -> latch_state * E)
  (c : closing) : Prop := forall s e, fst (G (s, e)) = close s c.

Lemma going_in_stays_shut : forall E (G : latch_state * E -> latch_state * E) c,
  moves_like_going_in G c -> stays_shut G.
Proof. intros E G c H [] e Hs; rewrite H; [contradiction | reflexivity | reflexivity]. Qed.

(** * Counting lemmas *)

Lemma nodup_map_on : forall {A B : Type} (g : A -> B) (l : list A), NoDup l ->
  (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
Proof.
  intros A B g l. induction l as [|a l IH]; intros H Inj; simpl; [constructor|].
  inversion H; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [y [E Hy]].
    assert (a = y) by (apply Inj; [left; reflexivity | right; exact Hy | symmetry; exact E]).
    subst. contradiction.
  - apply IH; auto. intros x y Hx Hy E. apply Inj; [right | right |]; auto.
Qed.

Lemma nodup_app : forall {A : Type} (l1 l2 : list A), NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 H1 H2 D; simpl; [exact H2|].
  inversion H1; subst. constructor.
  - intro Hin. apply in_app_or in Hin as [Hin | Hin]; [contradiction | apply (D a); [left|]; auto].
  - apply IH; auto. intros x Hx Hy. apply (D x); [right|]; auto.
Qed.

Lemma nodup_prod : forall {A B : Type} (l : list A) (l' : list B),
  NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  intros A B l l' H H'. induction H as [|a l Ha H IH]; simpl; [constructor|].
  apply nodup_app; [| exact IH |].
  - apply nodup_map_on; [exact H' |]. intros x y _ _ E. injection E. auto.
  - intros [u v] Hx Hy. apply in_map_iff in Hx as [w [Ew _]]. injection Ew as <- _.
    apply in_prod_iff in Hy as [Hu _]. contradiction.
Qed.

(** Distinct whole numbers all below r are at most r of them. *)
Lemma few_below : forall (l : list nat) r, NoDup l -> (forall x, In x l -> x < r) ->
  length l <= r.
Proof.
  intros l r H B. rewrite <- (seq_length r 0). apply NoDup_incl_length; [exact H |].
  intros x Hx. apply in_seq. specialize (B x Hx). lia.
Qed.

(** n distinct whole numbers reach n - 1. *)
Lemma some_reaches : forall (l : list nat), NoDup l -> 0 < length l ->
  exists y, In y l /\ length l - 1 <= y.
Proof.
  intros l H Hn. destruct (existsb (fun y => length l - 1 <=? y) l) eqn:B.
  - apply existsb_exists in B as [y [Hy Hle]]. apply Nat.leb_le in Hle. eauto.
  - exfalso. assert (Hall : forall y, In y l -> y < length l - 1).
    { intros y Hy. destruct (Nat.le_gt_cases (length l - 1) y) as [Hle | Hlt]; [| exact Hlt].
      exfalso. assert (existsb (fun y => length l - 1 <=? y) l = true).
      { apply existsb_exists. exists y. split; [exact Hy | apply Nat.leb_le; exact Hle]. }
      congruence. }
    pose proof (few_below l (length l - 1) H Hall). lia.
Qed.

Lemma pair_eq_of : forall {A B : Type} (x y : A * B), fst x = fst y -> snd x = snd y -> x = y.
Proof. intros A B [a b] [c d]. simpl. intros -> ->. reflexivity. Qed.

(** * Part one.  Both roads: how much room *)

(** ** Any pile, any part *)

Section Pile.

Variables P E : Type.
Variable G : P * E -> P * E.

(** Whatever states of the whole are in play, if they all land with the
    part in one place and the whole never forgets on them, they land on as
    many different outside states as there were of them. *)
Theorem a_pile_lands_on_as_many_outside_states_as_it_had :
  forall (D : list (P * E)) (q : P), NoDup D -> never_forgets_on D G ->
  (forall x, In x D -> fst (G x) = q) ->
  NoDup (map (fun x => snd (G x)) D) /\ length (map (fun x => snd (G x)) D) = length D.
Proof.
  intros D q HD Hnf Hq. split; [| apply map_length].
  apply nodup_map_on; [exact HD |]. intros x y Hx Hy Exy.
  apply Hnf; auto. apply pair_eq_of; [rewrite (Hq x Hx), (Hq y Hy); reflexivity | exact Exy].
Qed.

(** k ways of the part, landing on one, from every outside state in E0:
    the outside lands on k times as many states, and any room that holds
    where it lands has at least k times |E0| places. *)
Theorem k_ways_need_k_times_the_room :
  forall (K : list P) (E0 : list E) (q : P),
  NoDup K -> NoDup E0 -> never_forgets_on (list_prod K E0) G ->
  (forall p e, In p K -> In e E0 -> fst (G (p, e)) = q) ->
  NoDup (map (fun x => snd (G x)) (list_prod K E0)) /\
  length (map (fun x => snd (G x)) (list_prod K E0)) = length K * length E0 /\
  forall room : list E, (forall p e, In p K -> In e E0 -> In (snd (G (p, e))) room) ->
    length K * length E0 <= length room.
Proof.
  intros K E0 q HK HE Hnf Hq.
  assert (Hq' : forall x, In x (list_prod K E0) -> fst (G x) = q).
  { intros [p e] Hx. apply in_prod_iff in Hx as [Hp He]. apply Hq; auto. }
  destruct (a_pile_lands_on_as_many_outside_states_as_it_had (list_prod K E0) q
              (nodup_prod K E0 HK HE) Hnf Hq') as [Hnd Hlen].
  rewrite prod_length in Hlen. split; [exact Hnd | split; [exact Hlen |]].
  intros room Hroom. rewrite <- Hlen. apply NoDup_incl_length; [exact Hnd |].
  intros y Hy. apply in_map_iff in Hy as [[p e] [<- Hx]].
  apply in_prod_iff in Hx as [Hp He]. apply Hroom; auto.
Qed.

End Pile.

(** ** The point: shutting both roads doubles the outside *)

(** Every outside state in E0, with the point open or with it already shut
    the matching way. *)
Definition roads {E : Type} (c : closing) (E0 : list E) : list (latch_state * E) :=
  list_prod [open_both; shut c] E0.

Lemma two_roads_nodup : forall c, NoDup [open_both; shut c].
Proof.
  intro c. constructor; [| constructor; [simpl; tauto | constructor]].
  simpl. intros [H | []]. exact (shut_not_open c H).
Qed.

Definition landings {E : Type} (G : latch_state * E -> latch_state * E)
  (D : list (latch_state * E)) : list E := map (fun x => snd (G x)) D.

(** Shut from both roads, over every outside state in E0, by a whole that
    never forgets on those states: the outside lands on exactly 2 |E0|
    different states.  Not "at least" only: exactly, for every such rule.
    One bit goes outside, no less and no more. *)
Theorem shutting_both_roads_doubles_the_outside :
  forall E (G : latch_state * E -> latch_state * E) c (E0 : list E),
  NoDup E0 -> never_forgets_on (roads c E0) G ->
  (forall e, In e E0 -> fst (G (open_both, e)) = shut c /\ fst (G (shut c, e)) = shut c) ->
  NoDup (landings G (roads c E0)) /\ length (landings G (roads c E0)) = 2 * length E0.
Proof.
  intros E G c E0 HE Hnf Hmv.
  destruct (k_ways_need_k_times_the_room latch_state E G [open_both; shut c] E0 (shut c)
              (two_roads_nodup c) HE Hnf) as [Hnd [Hlen _]].
  - intros p e Hp He. destruct Hp as [<- | [<- | []]]; apply Hmv; exact He.
  - split; [exact Hnd | exact Hlen].
Qed.

(** So any room that holds where the outside lands has at least twice as
    many places as E0. *)
Theorem the_outside_needs_twice_the_room :
  forall E (G : latch_state * E -> latch_state * E) c (E0 : list E),
  NoDup E0 -> never_forgets_on (roads c E0) G ->
  (forall e, In e E0 -> fst (G (open_both, e)) = shut c /\ fst (G (shut c, e)) = shut c) ->
  forall room : list E, (forall x, In x (roads c E0) -> In (snd (G x)) room) ->
  2 * length E0 <= length room.
Proof.
  intros E G c E0 HE Hnf Hmv room Hroom.
  destruct (shutting_both_roads_doubles_the_outside E G c E0 HE Hnf Hmv) as [Hnd Hlen].
  rewrite <- Hlen. apply NoDup_incl_length; [exact Hnd |].
  intros y Hy. unfold landings in Hy. apply in_map_iff in Hy as [x [<- Hx]]. apply Hroom. exact Hx.
Qed.

(** The same for a whole that never forgets anywhere and moves the point
    like going in whatever the outside is doing. *)
Corollary a_whole_that_never_forgets_doubles_the_outside :
  forall E (G : latch_state * E -> latch_state * E) c,
  never_forgets G -> moves_like_going_in G c ->
  forall E0 : list E, NoDup E0 ->
  NoDup (landings G (roads c E0)) /\ length (landings G (roads c E0)) = 2 * length E0.
Proof.
  intros E G c Hnf Hmv E0 HE. apply shutting_both_roads_doubles_the_outside;
    [exact HE | apply never_forgets_everywhere_on; exact Hnf |].
  intros e _. rewrite !Hmv. split; [reflexivity | destruct c; reflexivity].
Qed.

(** With the outside a number and E0 the first M numbers, some road lands
    the outside at 2M - 1 or more: in the worst case the outside's number
    needs one more binary digit than the biggest number it started at. *)
Theorem one_more_digit_for_the_worst :
  forall (G : latch_state * nat -> latch_state * nat) c M, 0 < M ->
  never_forgets_on (roads c (seq 0 M)) G ->
  (forall e, e < M -> fst (G (open_both, e)) = shut c /\ fst (G (shut c, e)) = shut c) ->
  exists x, In x (roads c (seq 0 M)) /\ 2 * M - 1 <= snd (G x).
Proof.
  intros G c M HM Hnf Hmv.
  destruct (shutting_both_roads_doubles_the_outside nat G c (seq 0 M) (seq_NoDup M 0) Hnf)
    as [Hnd Hlen].
  { intros e He. apply in_seq in He. apply Hmv. lia. }
  rewrite seq_length in Hlen.
  destruct (some_reaches _ Hnd) as [y [Hy Hle]]; [lia |].
  unfold landings in Hy. apply in_map_iff in Hy as [x [Ex Hx]].
  exists x. split; [exact Hx |]. rewrite Ex. lia.
Qed.

(** ** When the outside already holds the road *)

(** The doubling needs every outside state to come with both roads.  In
    general the states in play are any list D of (point, outside) states
    the move shuts, and B is the list of outside states that occur in D.
    Then the outside after holds exactly |D| states, which lies between |B|
    and 2 |B|.  It is 2 |B| exactly when every outside state in B comes
    with both roads, and |B| exactly when the outside already told D's
    states apart: then the shutting needs no new room at all. *)
Theorem the_outside_grows_by_exactly_what_it_did_not_hold :
  forall E (G : latch_state * E -> latch_state * E) c (D : list (latch_state * E)) (B : list E),
  NoDup D -> NoDup B -> never_forgets_on D G ->
  (forall x, In x D -> fst (G x) = shut c) ->
  incl D (roads c B) -> (forall e, In e B -> exists x, In x D /\ snd x = e) ->
  NoDup (landings G D) /\ length (landings G D) = length D /\
  length B <= length D <= 2 * length B /\
  (length D = 2 * length B <-> incl (roads c B) D) /\
  (length D = length B <-> NoDup (map snd D)).
Proof.
  intros E G c D B HD HB Hnf Hq Hinc Hcov.
  destruct (a_pile_lands_on_as_many_outside_states_as_it_had latch_state E G D (shut c) HD Hnf Hq)
    as [Hnd Hlen].
  assert (HrB : length (roads c B) = 2 * length B) by (unfold roads; rewrite prod_length; reflexivity).
  assert (HBD : incl B (map snd D)).
  { intros e He. destruct (Hcov e He) as [x [Hx <-]]. apply in_map. exact Hx. }
  assert (Hlo : length B <= length D).
  { rewrite <- (map_length snd D). apply NoDup_incl_length; [exact HB | exact HBD]. }
  assert (Hhi : length D <= 2 * length B).
  { rewrite <- HrB. apply NoDup_incl_length; [exact HD | exact Hinc]. }
  split; [exact Hnd |]. split; [exact Hlen |]. split; [lia |]. split.
  - split.
    + intro Heq. apply NoDup_length_incl; [exact HD | lia | exact Hinc].
    + intro Hin. apply Nat.le_antisymm; [exact Hhi |].
      rewrite <- HrB. apply NoDup_incl_length; [| exact Hin].
      unfold roads. apply nodup_prod; [apply two_roads_nodup | exact HB].
  - split.
    + intro Heq. eapply NoDup_incl_NoDup; [exact HB | rewrite map_length; lia | exact HBD].
    + intro Hsnd. apply Nat.le_antisymm; [| exact Hlo].
      rewrite <- (map_length snd D). apply NoDup_incl_length; [exact Hsnd |].
      intros e He. apply in_map_iff in He as [[s e'] [<- Hx]].
      apply Hinc in Hx. unfold roads in Hx. apply in_prod_iff in Hx as [_ He']. exact He'.
Qed.

(** * The exact rule: keep *)

(** Open goes to shut with 2n + 1, the matching shut doubles n, the other
    shut stays as it is.  Restated from ch00_free_alone.v. *)
Definition keep (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => (shut c, 2 * n + 1)
  | _ => if is_shut_by s c then (s, 2 * n) else (s, n)
  end.

Theorem keep_never_forgets_and_moves_like_going_in : forall c,
  never_forgets (keep c) /\ moves_like_going_in (keep c) c.
Proof.
  intro c. split.
  - intros [s n] [t m] H. destruct s, t, c; simpl in H; injection H; intros;
      first [discriminate | reflexivity | f_equal; lia | exfalso; lia].
  - intros [] e; destruct c; reflexivity.
Qed.

(** From the first M numbers, keep lands the outside on exactly the first
    2M numbers: every one of them, and nothing past them.  No rule can use
    less room, and keep wastes none. *)
Theorem keep_fills_exactly_twice_the_room : forall c M n,
  In n (landings (keep c) (roads c (seq 0 M))) <-> n < 2 * M.
Proof.
  intros c M n. unfold landings, roads. rewrite in_map_iff. split.
  - intros [[s e] [<- Hx]]. apply in_prod_iff in Hx as [Hs He]. apply in_seq in He.
    destruct Hs as [<- | [<- | []]]; destruct c; simpl; lia.
  - intro Hn. destruct (Nat.Even_or_Odd n) as [[e He] | [e He]].
    + exists (shut c, e). split.
      * destruct c; simpl; lia.
      * apply in_prod_iff. split; [right; left; reflexivity | apply in_seq; lia].
    + exists (open_both, e). split.
      * simpl. lia.
      * apply in_prod_iff. split; [left; reflexivity | apply in_seq; lia].
Qed.

(** And keep's worst landing from the first M numbers is exactly 2M - 1. *)
Theorem keep_needs_exactly_one_more_digit : forall c M, 0 < M ->
  (exists x, In x (roads c (seq 0 M)) /\ snd (keep c x) = 2 * M - 1) /\
  (forall x, In x (roads c (seq 0 M)) -> snd (keep c x) <= 2 * M - 1).
Proof.
  intros c M HM. split.
  - exists (open_both, M - 1). split.
    + apply in_prod_iff. split; [left; reflexivity | apply in_seq; lia].
    + simpl. lia.
  - intros x Hx. assert (H : In (snd (keep c x)) (landings (keep c) (roads c (seq 0 M)))).
    { unfold landings. exact (in_map (fun y => snd (keep c y)) _ _ Hx). }
    apply keep_fills_exactly_twice_the_room in H. lia.
Qed.

(** When the outside already holds the road, the shutting needs no new
    room.  Start with the point open and the outside at 0, or shut and the
    outside at 1.  Keep lands them on outside 1 and 2: two outside states
    before, two after. *)
Theorem when_the_outside_already_holds_the_road_it_needs_no_new_room : forall c,
  let D := [(open_both, 0); (shut c, 1)] in
  map snd D = [0; 1] /\ landings (keep c) D = [1; 2] /\
  length (landings (keep c) D) = length (map snd D).
Proof. intros [] D; repeat split. Qed.

(** * The room factor of any move, exactly *)

(** The outside is a number.  A whole fits in a factor r when, for every M,
    the first M outside numbers land below r times M: the outside's room
    grows by at most the factor r. *)
Section Factor.

Variable P : Type.
Variable P_eq : forall a b : P, {a = b} + {a <> b}.
Variable all : list P.
Hypothesis all_nodup : NoDup all.
Hypothesis all_full : forall p, In p all.
Variable f : P -> P.

Definition same (q : P) (p : P) : bool := if P_eq (f p) q then true else false.

(** The pile on q: the ways of the part that the move lands on q. *)
Definition pile (q : P) : list P := filter (same q) all.

Definition carries (G : P * nat -> P * nat) : Prop := forall p n, fst (G (p, n)) = f p.

Definition fits (G : P * nat -> P * nat) (r : nat) : Prop :=
  forall p n M, n < M -> snd (G (p, n)) < r * M.

(** Where p stands in its pile: how many of its pile come before it in
    the list. *)
Fixpoint rank (l : list P) (p : P) : nat :=
  match l with
  | [] => 0
  | x :: l' => if P_eq x p then 0 else (if P_eq (f x) (f p) then 1 else 0) + rank l' p
  end.

Lemma rank_lt : forall l p, In p l -> rank l p < length (filter (same (f p)) l).
Proof.
  induction l as [|x l IH]; intros p Hp; [destruct Hp |]. simpl.
  unfold same at 1. destruct (P_eq x p) as [<- | Hxp].
  - destruct (P_eq (f x) (f x)) as [_ | Hn]; [simpl; lia | contradiction].
  - destruct Hp as [Hxp' | Hp]; [contradiction |]. specialize (IH p Hp).
    destruct (P_eq (f x) (f p)); simpl; lia.
Qed.

Lemma rank_inj : forall l p p', In p l -> In p' l -> f p = f p' -> rank l p = rank l p' -> p = p'.
Proof.
  induction l as [|x l IH]; intros p p' Hp Hp' Hf Hr; [destruct Hp |]. simpl in Hr.
  destruct (P_eq x p) as [<- | Hxp], (P_eq x p') as [<- | Hxp']; [reflexivity | | |].
  - rewrite Hf in Hr. destruct (P_eq (f p') (f p')); [simpl in Hr; lia | contradiction].
  - rewrite <- Hf in Hr. destruct (P_eq (f p) (f p)); [simpl in Hr; lia | contradiction].
  - destruct Hp as [E | Hp]; [contradiction |]. destruct Hp' as [E | Hp']; [contradiction |].
    rewrite Hf in Hr. apply IH; auto. lia.
Qed.

(** The labelled rule: the part moves as the move says, and the outside's
    number n becomes r n plus the part's place in its pile. *)
Definition labelled (r : nat) (x : P * nat) : P * nat :=
  (f (fst x), r * snd x + rank all (fst x)).

Lemma split_unique : forall r a b n m, a < r -> b < r -> r * n + a = r * m + b -> n = m /\ a = b.
Proof.
  intros r a b n m Ha Hb E.
  destruct (Nat.lt_trichotomy n m) as [Hl | [Heq | Hg]].
  - exfalso. assert (r * (n + 1) <= r * m) by (apply Nat.mul_le_mono_l; lia). nia.
  - subst. lia.
  - exfalso. assert (r * (m + 1) <= r * n) by (apply Nat.mul_le_mono_l; lia). nia.
Qed.

(** The least room factor a never-forgetting whole needs to carry the move
    is exactly the size of its biggest pile: there is one fitting in the
    factor r exactly when no pile has more than r ways in it. *)
Theorem room_factor_is_the_biggest_pile : forall r,
  (exists G, never_forgets G /\ carries G /\ fits G r) <-> (forall q, length (pile q) <= r).
Proof.
  intro r. split.
  - intros [G [Hnf [Hc Hfit]]] q.
    destruct (k_ways_need_k_times_the_room P nat G (pile q) [0] q
                (NoDup_filter _ all_nodup) (NoDup_cons _ (fun H : In 0 [] => H) (NoDup_nil _))
                (never_forgets_everywhere_on G _ Hnf)) as [Hnd [Hlen _]].
    + intros p e Hp _. rewrite Hc. unfold pile in Hp. apply filter_In in Hp as [_ Hs].
      unfold same in Hs. destruct (P_eq (f p) q); [exact e0 | discriminate].
    + simpl in Hlen. rewrite Nat.mul_1_r in Hlen. rewrite <- Hlen.
      apply few_below; [exact Hnd |].
      intros y Hy. apply in_map_iff in Hy as [[p e] [<- Hx]].
      apply in_prod_iff in Hx as [_ [<- | []]].
      specialize (Hfit p 0 1 Nat.lt_0_1). lia.
  - intro Hpile. exists (labelled r).
    assert (Hrank : forall p, rank all p < r).
    { intro p. pose proof (rank_lt all p (all_full p)). specialize (Hpile (f p)).
      unfold pile in Hpile. lia. }
    split; [| split].
    + intros [p n] [p' n'] E. unfold labelled in E. simpl in E. injection E as Hf Hs.
      destruct (split_unique r _ _ n n' (Hrank p) (Hrank p') Hs) as [-> Hr].
      f_equal. apply rank_inj with all; auto.
    + intros p n. reflexivity.
    + intros p n M HnM. unfold labelled. simpl. specialize (Hrank p).
      assert (r * (n + 1) <= r * M) by (apply Nat.mul_le_mono_l; lia). nia.
Qed.

(** In binary digits: the outside's number can grow by d digits per move
    exactly when no pile has more than 2^d ways. *)
Corollary digits_are_the_halvings_of_the_biggest_pile : forall d,
  (exists G, never_forgets G /\ carries G /\ fits G (2 ^ d)) <-> (forall q, length (pile q) <= 2 ^ d).
Proof. intro d. apply room_factor_is_the_biggest_pile. Qed.

End Factor.

(** ** Going in, as a move on the point's three ways *)

Definition latch_all : list latch_state := [open_both; closed_is; closed_isnt].

Lemma latch_all_nodup : NoDup latch_all.
Proof.
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate | constructor].
Qed.

Lemma latch_all_full : forall s, In s latch_all.
Proof. intros []; simpl; auto. Qed.

(** Going in needs the outside to grow by a factor of two, and two is
    enough: one binary digit. *)
Theorem going_in_needs_factor_two : forall c r,
  (exists G, never_forgets G /\ carries latch_state (fun s => close s c) G /\ fits latch_state G r)
  <-> 2 <= r.
Proof.
  intros c r.
  rewrite (room_factor_is_the_biggest_pile latch_state latch_eq latch_all latch_all_nodup latch_all_full).
  split.
  - intro H. specialize (H (shut c)). destruct c; vm_compute in H; exact H.
  - intros Hr q. destruct c, q; vm_compute; lia.
Qed.

(** ** The eight-state machine of chapter twenty-one *)

(** Four slots and one flag.  Stamp sets the flag and goes to the
    next slot; jump goes to a chosen slot; next goes to the next slot.
    Restated from coq/kernel/nfi/FiniteCertMachine.v. *)
Inductive Slot := L0 | L1 | L2 | L3.

Definition next_slot (p : Slot) : Slot :=
  match p with L0 => L1 | L1 => L2 | L2 => L3 | L3 => L0 end.

Definition FState : Type := (Slot * bool)%type.

Definition fstate_eq : forall a b : FState, {a = b} + {a <> b}.
Proof. decide equality; [decide equality | decide equality]. Defined.

Inductive FInstr := FCertify | FJump (a : Slot) | FNext.

Definition fstep (x : FState) (i : FInstr) : FState :=
  match i with
  | FCertify => (next_slot (fst x), true)
  | FJump a => (a, snd x)
  | FNext => (next_slot (fst x), snd x)
  end.

Definition fcost (i : FInstr) : nat :=
  match i with FCertify => 1 | FJump _ => 2 | FNext => 0 end.

Definition all_fstates : list FState :=
  [(L0, false); (L1, false); (L2, false); (L3, false);
   (L0, true); (L1, true); (L2, true); (L3, true)].

Lemma all_fstates_nodup : NoDup all_fstates.
Proof.
  repeat constructor; simpl; intuition discriminate.
Qed.

Lemma all_fstates_full : forall x, In x all_fstates.
Proof. intros [[] []]; simpl; tauto. Qed.

(** Every move's price is exactly the least number of binary digits the
    outside must grow by, for a whole that never forgets to carry the
    move. *)
Theorem the_price_is_the_least_digits_of_room : forall i d,
  (exists G, never_forgets G /\ carries FState (fun x => fstep x i) G /\ fits FState G (2 ^ d))
  <-> fcost i <= d.
Proof.
  intros i d.
  rewrite (digits_are_the_halvings_of_the_biggest_pile FState fstate_eq all_fstates
             all_fstates_nodup all_fstates_full).
  split.
  - intro H. destruct i as [| a |]; simpl.
    + specialize (H (L1, true)). vm_compute in H.
      destruct d; [simpl in H; lia | lia].
    + specialize (H (a, false)). destruct a; vm_compute in H;
        (destruct d as [| [| d]]; [simpl in H; lia | simpl in H; lia | lia]).
    + lia.
  - intros Hd q. apply Nat.le_trans with (2 ^ fcost i); [| apply Nat.pow_le_mono_r; lia].
    destruct i as [| a |]; [| destruct a |]; destruct q as [[] []]; vm_compute; lia.
Qed.

(** ** An AND gate: room is not counted in whole digits *)

(** Two bits; the move writes their AND into the first and clears the
    second.  Three of the four ways land on one. *)
Definition and_gate (x : bool * bool) : bool * bool := (andb (fst x) (snd x), false).

Definition bb_eq : forall a b : bool * bool, {a = b} + {a <> b}.
Proof. decide equality; decide equality. Defined.

Definition all_bb : list (bool * bool) := [(false, false); (false, true); (true, false); (true, true)].

Lemma all_bb_nodup : NoDup all_bb.
Proof. repeat constructor; simpl; intuition discriminate. Qed.

Lemma all_bb_full : forall x, In x all_bb.
Proof. intros [[] []]; simpl; tauto. Qed.

(** The outside must grow by a factor of three, and three is enough; that
    is log2 3, about 1.58 halvings, while whole binary digits need two. *)
Theorem and_gate_needs_factor_three : forall r,
  (exists G, never_forgets G /\ carries (bool * bool) and_gate G /\ fits (bool * bool) G r)
  <-> 3 <= r.
Proof.
  intro r.
  rewrite (room_factor_is_the_biggest_pile (bool * bool) bb_eq all_bb all_bb_nodup all_bb_full).
  split.
  - intro H. specialize (H (false, false)). vm_compute in H. exact H.
  - intros Hr q. destruct q as [[] []]; vm_compute; lia.
Qed.

Corollary and_gate_digits : forall d,
  (exists G, never_forgets G /\ carries (bool * bool) and_gate G /\ fits (bool * bool) G (2 ^ d))
  <-> 2 <= d.
Proof.
  intro d. rewrite and_gate_needs_factor_three. split.
  - intro H. destruct d as [| [| d]]; simpl in H; lia.
  - intro H. replace d with (2 + (d - 2)) by lia. rewrite Nat.pow_add_r.
    assert (1 <= 2 ^ (d - 2)) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia). simpl. lia.
Qed.

(** * Part two.  The known start *)

(** ** The point alone *)

(** Swap open and shut-as-the-point.  It never forgets and shuts a known
    open point, with nothing beside it to pay; and it takes the shut point
    back to open, so it breaks "stays shut", on a state a run from open
    never starts from. *)
Definition swap_in (s : latch_state) : latch_state :=
  match s with open_both => closed_is | closed_is => open_both | closed_isnt => closed_isnt end.

Theorem alone_a_known_open_point_shuts_for_nothing_if_shut_may_reopen :
  never_forgets swap_in /\ swap_in open_both = closed_is /\ swap_in closed_is = open_both.
Proof. split; [intros [] [] H; simpl in H; congruence | split; reflexivity]. Qed.

(** And that is forced: alone, a move that never forgets and shuts the
    known open point doesn't keep the shut point it lands on. *)
Theorem alone_the_move_that_shuts_does_not_keep_it_shut :
  forall step c, never_forgets step -> step open_both = shut c -> step (shut c) <> shut c.
Proof.
  intros step c Hnf Ho Hs.
  assert (H : step (shut c) = step open_both) by congruence.
  apply Hnf in H. exact (shut_not_open c H).
Qed.

(** Moves picked from outside the point: swap once, then do nothing
    forever.  The point shuts and stays shut on the run forever, and
    nothing merges.  No outside is counted, but whatever picks the moves
    knows the time, and that clock is an outside nobody counted.  Counted,
    it's an endless outside (the_clock_is_an_endless_outside in
    ch00_free_trilemma.v); a clock with finitely many readings can't do it
    (e4 in ch00_free_loopholes.v); and the swap at time 0 reopens a point
    that was already shut. *)
Definition picked (t : nat) : latch_state -> latch_state :=
  match t with 0 => swap_in | _ => fun s => s end.

Fixpoint run_picked (t : nat) : latch_state :=
  match t with 0 => open_both | S k => picked k (run_picked k) end.

Theorem picked_from_outside_it_shuts_for_good_for_nothing :
  (forall t, never_forgets (picked t)) /\ forall t, 1 <= t -> run_picked t = closed_is.
Proof.
  split.
  - intros [| t]; simpl; [exact (proj1 alone_a_known_open_point_shuts_for_nothing_if_shut_may_reopen) |].
    intros x y H. exact H.
  - induction t as [| t IH]; intro Ht; [lia |]. simpl.
    destruct t; [reflexivity | simpl; apply IH; lia].
Qed.

(** ** A finite room: a point that stays shut never shuts, known start or not *)

(** Let a finite list of outside states be the room.  If the shut point's
    outside stays in the room, the whole never forgets on the states in
    play, and the shut point stays shut whatever the outside is doing,
    then the point can't be shut from open into the room even once, even
    from one known outside state.  The shut point's outside moves one to
    one through a finite room, so it fills every place, and the open point
    has nowhere left to land. *)
Theorem a_finite_room_that_loses_nothing_never_shuts_from_any_start :
  forall E (room : list E) (G : latch_state * E -> latch_state * E) c e0,
  NoDup room ->
  (forall e, In e room -> In (snd (G (shut c, e))) room) ->
  In (snd (G (open_both, e0))) room ->
  never_forgets_on ((open_both, e0) :: map (pair (shut c)) room) G ->
  (forall e, In e room -> fst (G (shut c, e)) = shut c) ->
  fst (G (open_both, e0)) <> shut c.
Proof.
  intros E room G c e0 Hnd Hstay Hland Hnf Hss Ho.
  set (l := map (fun e => snd (G (shut c, e))) room).
  assert (Hl : NoDup l).
  { apply nodup_map_on; [exact Hnd |]. intros x y Hx Hy E1.
    assert (Hxy : (shut c, x) = (shut c, y)).
    { apply Hnf; [right; apply in_map; exact Hx | right; apply in_map; exact Hy |].
      apply pair_eq_of; [rewrite (Hss x Hx), (Hss y Hy); reflexivity | exact E1]. }
    injection Hxy. auto. }
  assert (Hfull : incl room l).
  { apply NoDup_length_incl; [exact Hl | unfold l; rewrite map_length; lia |].
    intros y Hy. unfold l in Hy. apply in_map_iff in Hy as [e [<- He]]. apply Hstay. exact He. }
  assert (Hin : In (snd (G (open_both, e0))) l) by (apply Hfull, Hland).
  unfold l in Hin. apply in_map_iff in Hin as [e [Ee He]].
  assert (Hsame : (shut c, e) = (open_both, e0)).
  { apply Hnf; [right; apply in_map; exact He | left; reflexivity |].
    apply pair_eq_of; [rewrite (Hss e He), Ho; reflexivity | exact Ee]. }
  injection Hsame as Hso _. exact (shut_not_open c Hso).
Qed.

(** With a finite outside, the whole outside is the room. *)
Corollary a_finite_world_that_loses_nothing_never_shuts_from_any_start :
  forall E (all : list E) (G : latch_state * E -> latch_state * E) c e0,
  NoDup all -> (forall e, In e all) ->
  never_forgets_on ((open_both, e0) :: map (pair (shut c)) all) G ->
  (forall e, fst (G (shut c, e)) = shut c) ->
  fst (G (open_both, e0)) <> shut c.
Proof.
  intros E all G c e0 Hnd Hall Hnf Hss.
  apply (a_finite_room_that_loses_nothing_never_shuts_from_any_start E all G c e0 Hnd);
    auto.
Qed.

(** ** Twice the room is enough in a finite world, if the point reopens elsewhere *)

(** On the world of outside numbers below 2M: open with n < M shuts with
    2n + 1, the matching shut with n < M doubles n, the matching shut with
    M <= n reopens with n - M, open with M <= n stays, the other shut stays.
    It keeps the world in its room, never forgets there, and shuts both
    roads from every outside number below M.  By the theorem above it has
    to reopen the point somewhere in the room; it does, above M. *)
Definition twice (M : nat) (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => if n <? M then (shut c, 2 * n + 1) else (open_both, n)
  | _ => if is_shut_by s c then (if n <? M then (s, 2 * n) else (open_both, n - M)) else (s, n)
  end.

Local Arguments Nat.ltb : simpl never.

Theorem twice_the_room_is_enough_in_a_finite_world_if_it_reopens_elsewhere : forall M c,
  (forall s n, n < 2 * M -> snd (twice M c (s, n)) < 2 * M) /\
  (forall x y, snd x < 2 * M -> snd y < 2 * M -> twice M c x = twice M c y -> x = y) /\
  (forall n, n < M -> fst (twice M c (open_both, n)) = shut c /\ fst (twice M c (shut c, n)) = shut c) /\
  (0 < M -> fst (twice M c (shut c, M)) = open_both).
Proof.
  intros M c. split; [| split; [| split]].
  - intros [] n Hn; destruct c; simpl; destruct (Nat.ltb_spec n M); simpl; lia.
  - intros [s n] [t m] Hn Hm H. simpl in Hn, Hm.
    destruct s, t, c; simpl in H;
      destruct (Nat.ltb_spec n M); destruct (Nat.ltb_spec m M);
      inversion H; subst;
      first [reflexivity | f_equal; lia | exfalso; lia].
  - intros n Hn. assert (B : n <? M = true) by (apply Nat.ltb_lt; exact Hn).
    destruct c; simpl; rewrite B; split; reflexivity.
  - intro HM. assert (B : M <? M = false) by (apply Nat.ltb_ge; lia).
    destruct c; simpl; rewrite B; reflexivity.
Qed.

(** ** The rule as a whole, known start: exactly an outside with a spare room *)

(** There is a whole that never forgets, keeps the shut point shut
    whatever the outside does, and shuts the known start (open, e0),
    exactly when the outside has a one-to-one move that misses some
    outside state: an outside whose room never runs out.  No finite outside
    has one. *)
Theorem a_known_start_needs_exactly_a_spare_room_outside :
  forall E (E_eq : forall a b : E, {a = b} + {a <> b}) c (e0 : E),
  (exists G : latch_state * E -> latch_state * E,
     never_forgets G /\ stays_shut G /\ fst (G (open_both, e0)) = shut c)
  <-> (exists h : E -> E, never_forgets h /\ exists e1, forall e, h e <> e1).
Proof.
  intros E E_eq c e0. split.
  - intros [G [Hnf [Hss Ho]]].
    exists (fun e => snd (G (shut c, e))). split.
    + intros x y Hxy.
      assert (H : (shut c, x) = (shut c, y)).
      { apply Hnf. apply pair_eq_of; [rewrite !Hss by apply shut_not_open; reflexivity | exact Hxy]. }
      injection H. auto.
    + exists (snd (G (open_both, e0))). intros e He.
      assert (H : (shut c, e) = (open_both, e0)).
      { apply Hnf. apply pair_eq_of; [rewrite Hss, Ho by apply shut_not_open; reflexivity | exact He]. }
      injection H as H _. exact (shut_not_open c H).
  - intros [h [Hh [e1 He1]]].
    set (G := fun x : latch_state * E =>
      let (s, e) := x in
      match s with
      | open_both => if E_eq e e0 then (shut c, e1) else (open_both, e)
      | _ => if is_shut_by s c then (s, h e) else (s, e)
      end).
    exists G. split; [| split].
    + intros [s e] [t e'] H. unfold G in H.
      destruct s, t, c; simpl in H;
        repeat match type of H with
        | context [E_eq ?a ?b] => destruct (E_eq a b)
        end; subst; inversion H; subst;
        first [ reflexivity
              | f_equal; apply Hh; assumption
              | exfalso; eapply He1; eassumption
              | exfalso; eapply He1; symmetry; eassumption
              | exfalso; eapply He1; reflexivity
              | contradiction ].
    + intros [] e Hs; unfold G; [contradiction | |]; destruct c; reflexivity.
    + unfold G. destruct (E_eq e0 e0) as [_ | Hn]; [reflexivity | contradiction].
Qed.

(** And no finite outside has a spare room: a one-to-one move on finitely
    many outside states lands on every one of them. *)
Corollary no_finite_outside_has_a_spare_room :
  forall E (all : list E), NoDup all -> (forall e, In e all) ->
  forall h : E -> E, never_forgets h -> forall e1, exists e, h e = e1.
Proof.
  intros E all Hnd Hall h Hh e1.
  assert (Hl : NoDup (map h all)) by (apply nodup_map_on; [exact Hnd | intros x y _ _; apply Hh]).
  assert (Hin : incl all (map h all)).
  { apply NoDup_length_incl; [exact Hl | rewrite map_length; lia | intros y _; apply Hall]. }
  pose proof (Hin e1 (Hall e1)) as H1. apply in_map_iff in H1 as [e [He _]]. eauto.
Qed.

(** Going in from both roads for every outside state, by a whole that
    never forgets, is possible exactly when the outside can hold two
    copies of itself one to one.  The known start asks for one spare
    room; both roads everywhere ask for room for two of the outside. *)
Theorem going_in_from_every_outside_needs_room_for_two_of_it :
  forall E c,
  (exists G : latch_state * E -> latch_state * E, never_forgets G /\ moves_like_going_in G c)
  <-> (exists j : bool * E -> E, one_to_one j).
Proof.
  intros E c. split.
  - intros [G [Hnf Hmv]].
    exists (fun x : bool * E => snd (G (if fst x then open_both else shut c, snd x))).
    intros [a e] [b e'] H. simpl in H.
    assert (Hf : forall (a : bool) e, fst (G (if a then open_both else shut c, e)) = shut c).
    { intros [] e2; rewrite Hmv; [reflexivity | destruct c; reflexivity]. }
    assert (Hp : (if a then open_both else shut c, e) = (if b then open_both else shut c, e')).
    { apply Hnf. apply pair_eq_of; [rewrite !Hf; reflexivity | exact H]. }
    destruct a, b; injection Hp; intros; subst;
      first [reflexivity | exfalso; eapply shut_not_open; eassumption
                         | exfalso; eapply shut_not_open; symmetry; eassumption].
  - intros [j Hj].
    set (G := fun x : latch_state * E =>
      let (s, e) := x in
      match s with
      | open_both => (shut c, j (true, e))
      | _ => if is_shut_by s c then (s, j (false, e)) else (s, e)
      end).
    exists G. split.
    + intros [s e] [t e'] H. unfold G in H.
      destruct s, t, c; simpl in H; injection H; intros; subst;
        first [ reflexivity
              | discriminate
              | (apply Hj in H0; injection H0; intros; subst; reflexivity)
              | (apply Hj in H0; discriminate) ].
    + intros [] e; unfold G; destruct c; reflexivity.
Qed.

(** ** Along a run that one rule keeps shut: a fresh outside state every tick *)

Fixpoint run {X : Type} (g : X -> X) (n : nat) (x : X) : X :=
  match n with 0 => x | S k => g (run g k x) end.

Section KnownRun.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.
Variable c : closing.
Variable e0 : E.
Variable T : nat.

Let x (t : nat) := run G t (open_both, e0).

(** Never forgets along the run: only on the states the run itself
    passes through in its first T ticks. *)
Hypothesis along : forall i j, i < T -> j < T -> G (x i) = G (x j) -> x i = x j.
(** And the point stays shut the way it shut along the run. *)
Hypothesis kept : forall t, 1 <= t <= T -> fst (x t) = shut c.

Lemma walk_back : forall i j, i <= j -> j <= T -> x i = x j -> x 0 = x (j - i).
Proof.
  induction i as [| i IH]; intros j Hij HjT E1.
  - rewrite Nat.sub_0_r. exact E1.
  - destruct j as [| j]; [lia |].
    assert (E2 : x i = x j) by (apply along; [lia | lia | exact E1]).
    replace (S j - S i) with (j - i) by lia. apply IH; [lia | lia | exact E2].
Qed.

(** The outside states at ticks 1 through T are all different: the outside
    takes a fresh state every tick, though there was only one road. *)
Theorem a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick :
  NoDup (map (fun t => snd (x t)) (seq 1 T)).
Proof.
  apply nodup_map_on; [apply seq_NoDup |]. intros i j Hi Hj E1.
  apply in_seq in Hi. apply in_seq in Hj.
  assert (Hx : forall a b, 1 <= a <= T -> 1 <= b <= T -> a < b -> x a <> x b).
  { intros a b Ha Hb Hab Eab.
    pose proof (walk_back a b (Nat.lt_le_incl _ _ Hab) (proj2 Hb) Eab) as H0.
    assert (Hk : fst (x (b - a)) = shut c) by (apply kept; lia).
    rewrite <- H0 in Hk. simpl in Hk. exact (shut_not_open c (eq_sym Hk)). }
  destruct (Nat.lt_trichotomy i j) as [Hl | [Heq | Hg]]; [| exact Heq |];
    exfalso; [apply (Hx i j) | apply (Hx j i)]; try lia;
    apply pair_eq_of; try (rewrite !kept by lia; reflexivity); congruence.
Qed.

(** So any room holding the outside along those ticks has at least T
    places. *)
Corollary T_ticks_need_T_outside_states : forall room : list E,
  (forall t, 1 <= t <= T -> In (snd (x t)) room) -> T <= length room.
Proof.
  intros room Hroom.
  rewrite <- (seq_length T 1), <- (map_length (fun t => snd (x t)) (seq 1 T)).
  apply NoDup_incl_length; [exact a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick |].
  intros y Hy. apply in_map_iff in Hy as [t [<- Ht]]. apply in_seq in Ht. apply Hroom. lia.
Qed.

End KnownRun.

(** A finite outside of N states buys a known-start shut at most N ticks
    of one rule. *)
Theorem a_finite_outside_buys_at_most_its_size_in_ticks :
  forall E (all : list E) (G : latch_state * E -> latch_state * E) c e0 T,
  (forall e, In e all) -> never_forgets G ->
  (forall t, 1 <= t <= T -> fst (run G t (open_both, e0)) = shut c) ->
  T <= length all.
Proof.
  intros E all G c e0 T Hall Hnf Hk.
  apply (T_ticks_need_T_outside_states E G c e0 T); [| exact Hk |].
  - intros i j _ _ H. apply Hnf. exact H.
  - intros t _. apply Hall.
Qed.

(** ** The counter: the bound met exactly, and the shutting step free *)

(** Open with outside 0 goes to shut with outside 0; open with outside
    n + 1 counts down; the matching shut counts up; the other shut stays.
    It never forgets anywhere and keeps the shut point shut whatever the
    outside does. *)
Definition counter (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => match n with 0 => (shut c, 0) | S m => (open_both, m) end
  | _ => if is_shut_by s c then (s, S n) else (s, n)
  end.

Theorem counter_never_forgets_and_keeps_shut : forall c,
  never_forgets (counter c) /\ stays_shut (counter c).
Proof.
  intro c. split.
  - intros [s n] [t m] H. destruct s, t, c, n, m; simpl in H; inversion H; subst;
      first [reflexivity | f_equal; lia | exfalso; lia].
  - intros [] e Hs; [contradiction | |]; destruct c, e; reflexivity.
Qed.

(** From the known start, the shutting step leaves the outside exactly as
    it was.  Room isn't spent on the move that shuts; the rule spends it on
    the ticks after. *)
Theorem the_shutting_step_itself_can_leave_the_outside_alone : forall c,
  counter c (open_both, 0) = (shut c, 0).
Proof. reflexivity. Qed.

(** After t ticks the outside reads t - 1: one fresh state a tick, exactly
    the least the theorem above allows. *)
Theorem the_counter_takes_exactly_one_fresh_state_a_tick : forall c t,
  1 <= t -> run (counter c) t (open_both, 0) = (shut c, t - 1).
Proof.
  intros c t Ht. induction t as [| t IH]; [lia |].
  destruct t as [| t]; [reflexivity |].
  simpl run. simpl run in IH. rewrite IH by lia. simpl.
  destruct c; simpl; f_equal; lia.
Qed.

(** And from outside 0 the counter shuts both roads too: open lands on
    outside 0, the matching shut on outside 1.  The road is kept as which
    of the two moved. *)
Theorem the_counter_shuts_both_roads_from_one_outside_state : forall c,
  counter c (open_both, 0) = (shut c, 0) /\ counter c (shut c, 0) = (shut c, 1).
Proof. intros []; split; reflexivity. Qed.

(** ** The cycle: a finite outside of N states buys exactly N ticks *)

(** On the world of outside numbers below N: open with 0 shuts with 0, the
    matching shut counts up, and at N - 1 it goes back to open with 0;
    everything else stays.  It must reopen somewhere, by the finite-world
    theorem; here it reopens at the top. *)
Definition cycle (N : nat) (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => match n with 0 => (shut c, 0) | _ => (open_both, n) end
  | _ => if is_shut_by s c then (if S n <? N then (s, S n) else (open_both, 0)) else (s, n)
  end.

Theorem the_cycle_stays_in_its_room_and_never_forgets_there : forall N c,
  (forall s n, n < N -> 0 < N -> snd (cycle N c (s, n)) < N) /\
  (forall x y, snd x < N -> snd y < N -> cycle N c x = cycle N c y -> x = y).
Proof.
  intros N c. split.
  - intros [] n Hn HN; destruct c; simpl;
      try (destruct n; simpl; lia);
      destruct (S n <? N) eqn:B; simpl; try apply Nat.ltb_lt in B; lia.
  - intros [s n] [t m] Hn Hm H. simpl in Hn, Hm.
    destruct s, t, c; simpl in H;
      try destruct n; try destruct m;
      repeat match type of H with
      | context [S ?a <? N] => let B := fresh "B" in destruct (S a <? N) eqn:B
      end;
      try apply Nat.ltb_lt in B; try apply Nat.ltb_ge in B;
      try apply Nat.ltb_lt in B0; try apply Nat.ltb_ge in B0;
      inversion H; subst;
      first [reflexivity | f_equal; lia | exfalso; lia].
Qed.

Theorem the_cycle_keeps_a_known_start_shut_exactly_N_ticks : forall N c, 0 < N ->
  (forall t, 1 <= t <= N -> run (cycle N c) t (open_both, 0) = (shut c, t - 1)) /\
  run (cycle N c) (S N) (open_both, 0) = (open_both, 0).
Proof.
  intros N c HN.
  assert (H : forall t, 1 <= t <= N -> run (cycle N c) t (open_both, 0) = (shut c, t - 1)).
  { induction t as [| t IH]; intro Ht; [lia |].
    destruct t as [| t]; [reflexivity |].
    simpl run. simpl run in IH. rewrite IH by lia.
    replace (S t - 1) with t by lia.
    destruct c; simpl; destruct (S t <? N) eqn:B;
      [reflexivity | apply Nat.ltb_ge in B; lia | reflexivity | apply Nat.ltb_ge in B; lia]. }
  split; [exact H |].
  simpl run. rewrite H by lia. replace (N - 1) with (N - 1) by reflexivity.
  destruct c; simpl; destruct (S (N - 1) <? N) eqn:B; try reflexivity;
    apply Nat.ltb_lt in B; lia.
Qed.

(** On a room of N outside numbers, with the whole kept in the room and
    never forgetting there, a known start stays shut at most N ticks; with
    the cycle above it stays shut exactly N.  So N outside states buy
    exactly N ticks of shut. *)
Lemma run_stays_in_the_room : forall N (G : latch_state * nat -> latch_state * nat) x0,
  snd x0 < N -> (forall s n, n < N -> snd (G (s, n)) < N) ->
  forall t, snd (run G t x0) < N.
Proof.
  intros N G x0 H0 Hin t. induction t as [| t IH]; [exact H0 |].
  simpl. destruct (run G t x0) as [s n]. apply Hin. exact IH.
Qed.

Theorem a_room_of_N_numbers_buys_a_known_shut_exactly_N_ticks : forall N c,
  (forall (G : latch_state * nat -> latch_state * nat) e0 T, e0 < N ->
     (forall s n, n < N -> snd (G (s, n)) < N) ->
     (forall x y, snd x < N -> snd y < N -> G x = G y -> x = y) ->
     (forall t, 1 <= t <= T -> fst (run G t (open_both, e0)) = shut c) ->
     T <= N) /\
  (0 < N -> forall t, 1 <= t <= N -> fst (run (cycle N c) t (open_both, 0)) = shut c).
Proof.
  intros N c. split.
  - intros G e0 T He0 Hin Hnf Hk.
    assert (Hw : forall t, snd (run G t (open_both, e0)) < N)
      by (apply run_stays_in_the_room; [exact He0 | exact Hin]).
    rewrite <- (seq_length N 0).
    apply (T_ticks_need_T_outside_states nat G c e0 T); [| exact Hk |].
    + intros i j _ _ H. apply Hnf; [apply Hw | apply Hw | exact H].
    + intros t _. apply in_seq. specialize (Hw t). lia.
  - intros HN t Ht. rewrite (proj1 (the_cycle_keeps_a_known_start_shut_exactly_N_ticks N c HN) t Ht).
    reflexivity.
Qed.

(** * Part three.  When every state also has a past *)

(** Reversible physics reads "never forgets" more strongly: every state
    has a past as well as one future.  Call a whole reversible when it
    never forgets and every state is landed on. *)
Definition every_state_has_a_past {X : Type} (f : X -> X) : Prop := forall y, exists x, f x = y.

(** A whole in which every state has a past can only carry a move whose
    every landing place is reached: a part state nothing lands on would
    have no past. *)
Theorem with_every_state_having_a_past_only_onto_moves_are_carried :
  forall P E (f : P -> P) (G : P * E -> P * E) (e : E),
  every_state_has_a_past G -> (forall p e', fst (G (p, e')) = f p) ->
  forall q, exists p, f p = q.
Proof.
  intros P E f G e Hpast Hc q. destruct (Hpast (q, e)) as [[p e'] H].
  exists p. rewrite <- (Hc p e'), H. reflexivity.
Qed.

(** So going in can't be carried for every outside state: nothing lands on
    open, whatever room the outside has. *)
Corollary with_every_state_having_a_past_going_in_everywhere_is_impossible :
  forall E (G : latch_state * E -> latch_state * E) c (e : E),
  every_state_has_a_past G -> moves_like_going_in G c -> False.
Proof.
  intros E G c e Hpast Hmv.
  destruct (with_every_state_having_a_past_only_onto_moves_are_carried latch_state E
              (fun s => close s c) G e Hpast Hmv open_both) as [s Hs].
  destruct s, c; discriminate.
Qed.

(** The counter is reversible: every state has a past. *)
Theorem the_counter_is_reversible : forall c, every_state_has_a_past (counter c).
Proof.
  intros c [s n]. destruct s.
  - exists (open_both, S n). reflexivity.
  - destruct c.
    + destruct n as [| n]; [exists (open_both, 0) | exists (closed_is, n)]; reflexivity.
    + exists (closed_is, n). reflexivity.
  - destruct c.
    + exists (closed_isnt, n). reflexivity.
    + destruct n as [| n]; [exists (open_both, 0) | exists (closed_isnt, n)]; reflexivity.
Qed.

(** Both roads, exactly doubled, reversibly.  Open below M shuts with
    2n + 1, open from M on counts down by M, the matching shut below M
    doubles, from M on it counts up by M, the other shut stays.  It never
    forgets, every state has a past, the shut point stays shut whatever the
    outside does, and from the first M numbers both roads land on exactly
    the first 2M. *)
Definition split_shift (M : nat) (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => if n <? M then (shut c, 2 * n + 1) else (open_both, n - M)
  | _ => if is_shut_by s c then (if n <? M then (s, 2 * n) else (s, n + M)) else (s, n)
  end.

Theorem split_shift_is_reversible_and_exact : forall M c,
  never_forgets (split_shift M c) /\ every_state_has_a_past (split_shift M c) /\
  stays_shut (split_shift M c) /\
  (forall n, n < M -> fst (split_shift M c (open_both, n)) = shut c /\
                      fst (split_shift M c (shut c, n)) = shut c) /\
  (forall k, In k (landings (split_shift M c) (roads c (seq 0 M))) <-> k < 2 * M).
Proof.
  intros M c. split; [| split; [| split; [| split]]].
  - intros [s n] [t m] H.
    destruct s, t, c; simpl in H;
      destruct (Nat.ltb_spec n M); destruct (Nat.ltb_spec m M);
      inversion H; subst;
      first [reflexivity | f_equal; lia | exfalso; lia].
  - intros [s k]. destruct s.
    + exists (open_both, k + M). simpl. destruct (Nat.ltb_spec (k + M) M); [lia |].
      f_equal. lia.
    + destruct c.
      * destruct (Nat.lt_ge_cases k (2 * M)) as [Hk | Hk].
        -- destruct (Nat.Even_or_Odd k) as [[h Hh] | [h Hh]].
           ++ exists (closed_is, h). simpl. destruct (Nat.ltb_spec h M); [f_equal; lia | lia].
           ++ exists (open_both, h). simpl. destruct (Nat.ltb_spec h M); [f_equal; lia | lia].
        -- exists (closed_is, k - M). simpl. destruct (Nat.ltb_spec (k - M) M); [lia | f_equal; lia].
      * exists (closed_is, k). reflexivity.
    + destruct c.
      * exists (closed_isnt, k). reflexivity.
      * destruct (Nat.lt_ge_cases k (2 * M)) as [Hk | Hk].
        -- destruct (Nat.Even_or_Odd k) as [[h Hh] | [h Hh]].
           ++ exists (closed_isnt, h). simpl. destruct (Nat.ltb_spec h M); [f_equal; lia | lia].
           ++ exists (open_both, h). simpl. destruct (Nat.ltb_spec h M); [f_equal; lia | lia].
        -- exists (closed_isnt, k - M). simpl. destruct (Nat.ltb_spec (k - M) M); [lia | f_equal; lia].
  - intros [] n Hs; [contradiction | |]; destruct c; simpl;
      destruct (Nat.ltb_spec n M); reflexivity.
  - intros n Hn. destruct c; simpl; destruct (Nat.ltb_spec n M); [split; reflexivity | lia
                                                                | split; reflexivity | lia].
  - intro k. unfold landings, roads. rewrite in_map_iff. split.
    + intros [[s e] [<- Hx]]. apply in_prod_iff in Hx as [Hs He]. apply in_seq in He.
      destruct Hs as [<- | [<- | []]]; destruct c; simpl;
        destruct (Nat.ltb_spec e M); simpl; lia.
    + intro Hk. destruct (Nat.Even_or_Odd k) as [[e He] | [e He]].
      * exists (shut c, e). split.
        -- destruct c; simpl; destruct (Nat.ltb_spec e M); simpl; lia.
        -- apply in_prod_iff. split; [right; left; reflexivity | apply in_seq; lia].
      * exists (open_both, e). split.
        -- simpl. destruct (Nat.ltb_spec e M); simpl; lia.
        -- apply in_prod_iff. split; [left; reflexivity | apply in_seq; lia].
Qed.

(** The past of a known open start that shuts.  With the shut point
    staying shut, every state in its past is open, and no two of them are
    the same: going back, the outside takes a fresh state every tick too.
    Nothing about forgetting is used; a repeat in the past would bring the
    run back to open in the future. *)
Lemma run_from_open_stays_shut : forall E (G : latch_state * E -> latch_state * E) c e0,
  stays_shut G -> fst (G (open_both, e0)) = shut c ->
  forall d, 1 <= d -> fst (run G d (open_both, e0)) = shut c.
Proof.
  intros E G c e0 Hss Ho d Hd. induction d as [| d IH]; [lia |].
  destruct d as [| d]; [exact Ho |].
  specialize (IH ltac:(lia)).
  change (fst (G (run G (S d) (open_both, e0))) = shut c).
  destruct (run G (S d) (open_both, e0)) as [s e]. simpl in IH. subst s.
  apply Hss. apply shut_not_open.
Qed.

Theorem a_known_open_start_that_shuts_was_open_forever_before :
  forall E (G : latch_state * E -> latch_state * E) c e0 (past : nat -> latch_state * E),
  stays_shut G -> fst (G (open_both, e0)) = shut c ->
  past 0 = (open_both, e0) -> (forall k, G (past (S k)) = past k) ->
  (forall k, fst (past k) = open_both) /\ (forall i j, i < j -> past i <> past j).
Proof.
  intros E G c e0 past Hss Ho H0 Hstep.
  assert (Hrun : forall i k, run G i (past (i + k)) = past k).
  { induction i as [| i IH]; intro k; [reflexivity |].
    change (G (run G i (past (S i + k))) = past k).
    replace (S i + k) with (i + S k) by lia. rewrite IH. apply Hstep. }
  split.
  - induction k as [| k IH]; [rewrite H0; reflexivity |].
    destruct (past (S k)) as [s e] eqn:Ep. simpl.
    destruct (latch_eq s open_both) as [-> | Hs]; [reflexivity |].
    exfalso. pose proof (Hss s e Hs) as Hk. rewrite <- Ep, Hstep, IH in Hk.
    exact (Hs (eq_sym Hk)).
  - intros i j Hij Eij.
    assert (Hback : past 0 = past (j - i)).
    { rewrite <- (Hrun i 0), <- (Hrun i (j - i)). rewrite Nat.add_0_r.
      replace (i + (j - i)) with j by lia. rewrite Eij. reflexivity. }
    assert (Hloop : run G (j - i) (open_both, e0) = (open_both, e0)).
    { pose proof (Hrun (j - i) 0) as R. rewrite Nat.add_0_r in R.
      rewrite <- Hback in R. rewrite H0 in R. exact R. }
    pose proof (run_from_open_stays_shut E G c e0 Hss Ho (j - i) ltac:(lia)) as Hs.
    rewrite Hloop in Hs. simpl in Hs. exact (shut_not_open c (eq_sym Hs)).
Qed.

(** The counter's past of (open, 0) is (open, k), counting down to 0. *)
Theorem the_counter_counts_down_to_the_shutting : forall c k,
  counter c (open_both, S k) = (open_both, k).
Proof. reflexivity. Qed.

(** * Assumptions *)

(** * Every result, checked *)
Print Assumptions shut_not_open.
Print Assumptions never_forgets_everywhere_on.
Print Assumptions going_in_stays_shut.
Print Assumptions nodup_map_on.
Print Assumptions nodup_app.
Print Assumptions nodup_prod.
Print Assumptions few_below.
Print Assumptions some_reaches.
Print Assumptions pair_eq_of.
Print Assumptions a_pile_lands_on_as_many_outside_states_as_it_had.
Print Assumptions k_ways_need_k_times_the_room.
Print Assumptions two_roads_nodup.
Print Assumptions shutting_both_roads_doubles_the_outside.
Print Assumptions the_outside_needs_twice_the_room.
Print Assumptions a_whole_that_never_forgets_doubles_the_outside.
Print Assumptions one_more_digit_for_the_worst.
Print Assumptions the_outside_grows_by_exactly_what_it_did_not_hold.
Print Assumptions keep_never_forgets_and_moves_like_going_in.
Print Assumptions keep_fills_exactly_twice_the_room.
Print Assumptions keep_needs_exactly_one_more_digit.
Print Assumptions when_the_outside_already_holds_the_road_it_needs_no_new_room.
Print Assumptions rank_lt.
Print Assumptions rank_inj.
Print Assumptions split_unique.
Print Assumptions room_factor_is_the_biggest_pile.
Print Assumptions digits_are_the_halvings_of_the_biggest_pile.
Print Assumptions latch_all_nodup.
Print Assumptions latch_all_full.
Print Assumptions going_in_needs_factor_two.
Print Assumptions all_fstates_nodup.
Print Assumptions all_fstates_full.
Print Assumptions the_price_is_the_least_digits_of_room.
Print Assumptions all_bb_nodup.
Print Assumptions all_bb_full.
Print Assumptions and_gate_needs_factor_three.
Print Assumptions and_gate_digits.
Print Assumptions alone_a_known_open_point_shuts_for_nothing_if_shut_may_reopen.
Print Assumptions alone_the_move_that_shuts_does_not_keep_it_shut.
Print Assumptions picked_from_outside_it_shuts_for_good_for_nothing.
Print Assumptions a_finite_room_that_loses_nothing_never_shuts_from_any_start.
Print Assumptions a_finite_world_that_loses_nothing_never_shuts_from_any_start.
Print Assumptions twice_the_room_is_enough_in_a_finite_world_if_it_reopens_elsewhere.
Print Assumptions a_known_start_needs_exactly_a_spare_room_outside.
Print Assumptions no_finite_outside_has_a_spare_room.
Print Assumptions going_in_from_every_outside_needs_room_for_two_of_it.
Print Assumptions walk_back.
Print Assumptions a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick.
Print Assumptions T_ticks_need_T_outside_states.
Print Assumptions a_finite_outside_buys_at_most_its_size_in_ticks.
Print Assumptions counter_never_forgets_and_keeps_shut.
Print Assumptions the_shutting_step_itself_can_leave_the_outside_alone.
Print Assumptions the_counter_takes_exactly_one_fresh_state_a_tick.
Print Assumptions the_counter_shuts_both_roads_from_one_outside_state.
Print Assumptions the_cycle_stays_in_its_room_and_never_forgets_there.
Print Assumptions the_cycle_keeps_a_known_start_shut_exactly_N_ticks.
Print Assumptions run_stays_in_the_room.
Print Assumptions a_room_of_N_numbers_buys_a_known_shut_exactly_N_ticks.
Print Assumptions with_every_state_having_a_past_only_onto_moves_are_carried.
Print Assumptions with_every_state_having_a_past_going_in_everywhere_is_impossible.
Print Assumptions the_counter_is_reversible.
Print Assumptions split_shift_is_reversible_and_exact.
Print Assumptions run_from_open_stays_shut.
Print Assumptions a_known_open_start_that_shuts_was_open_forever_before.
Print Assumptions the_counter_counts_down_to_the_shutting.
