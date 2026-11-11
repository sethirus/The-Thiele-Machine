(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be (latch_state) are restated word for
   word from ch00_the_point.v. *)
(** Shutting the point for free, tried one run at a time.  Every attempt
    below is either a checked world that gets out under a reading it names,
    or a proof of why it can't.

    Taken as given, and stated below as definitions: the point's three ways
    to be ([latch_state]); never forgetting, no two states landing on one
    ([never_forgets]); a whole, the point and an outside stepping together;
    a run from a start ([run]); shut the same way on steps 1 to N
    ([stays_shut]); and the rule on every outside state, once shut the edge
    stays shut the way it shut ([rule_everywhere]).

    1.  Along one run, in a whole that never forgets.
      back_to_start             a run on one state at two times is back at
                                its start after the gap between them.
      the_outside_never_repeats_while_shut
                                while the point sits shut, the outside is
                                somewhere new on every step.  Only the run
                                has to stay shut; the rule may be broken
                                anywhere else.
      a_shut_stretch_fits_in_its_room
                                so N steps shut need N outside states.
      shut_for_good_leaves_every_finite_room
                                shut for good, no finite list holds where
                                the outside goes.
      shut_for_good_visits_a_room_at_most_its_size
                                however long the run, the outside is in a
                                room of n states on at most n of its steps.
      shut_for_good_outgrows_every_bound
                                any size with finitely many outside states
                                below each bound grows without bound.
      a_finite_world_comes_back,
      in_a_finite_world_a_shut_point_opens_again
                                a finite whole that never forgets comes back
                                to its start within as many steps as it has
                                states, so a point that shuts there opens
                                again.
      one_shutting_under_the_rule_needs_an_endless_outside
                                with the rule on every outside state and
                                nothing forgotten, one outside state from
                                which the point shuts is enough to make the
                                outside endless.
      shutting_by_the_rule_writes_the_road
                                a move that keeps the rule at one outside
                                state and shuts the point there leaves the
                                outside different on the two roads in.
      a_stretch_shut_either_way_fits_in_twice_its_room
                                if shut may switch sides, N steps shut fit
                                in n outside states only when N is at most
                                2n.

    2.  The bounds are met.
      a_room_of_n_buys_exactly_n_steps
                                a cycle through n outside states keeps the
                                point shut exactly n steps, then opens it.
      a_room_of_n_buys_exactly_2n_steps_switching_ways
                                switching sides once, exactly 2n.
      cyc_never_forgets, cyc_run, cyc2_never_forgets, cyc2_run_is,
      cyc2_run_isnt             the steps under those two.

    3.  Worlds that get out under a reading, checked.
      the_shutting_step_can_leave_the_outside_alone
                                keep0 never forgets, keeps the rule on every
                                state, and shuts with the outside at 0
                                left at 0; the road already shut pays on
                                that step.
      the_swap_shuts_for_good_and_nothing_outside_records_it,
      clockswap_run_open, clockswap_run_shut
                                a clock outside swaps open and shut at time
                                0: the run from open shuts for good, the
                                point's part merges nothing, and the outside
                                is the same on both roads.  What breaks is
                                the rule: the point shut at time 0 reopens,
                                and the clock is endless.
      on_the_integers_it_shuts_for_good_with_every_state_one_past,
      conv_back_conv, conv_conv_back, conv_run
                                on the integers every state has exactly one
                                past and one future, the rule holds on every
                                state, and the point shuts for good, with
                                outside states no finite list holds.
      with_every_state_a_past_going_in_everywhere_fails
                                with every state having a past, something
                                has to land on open, so the point can't go
                                in from every outside state.
      the_belt_shuts_and_never_forgets_cell_by_cell
                                an endless tape outside, read cell by cell,
                                shuts the point, keeps the rule, and never
                                forgets.

    4.  Other meanings of "nothing is lost".
      every_state_a_past_is_not_enough
                                every state has a past, the rule holds, the
                                point shuts and the outside never moves, and
                                open and shut land on one: the merge is
                                still there.
      if_the_world_can_stop_the_point_alone_shuts_for_free
                                a step undefined on some states that lands
                                nothing on one shuts the point alone, which
                                then has no next state.
      keeping_only_the_road_a_finite_outside_suffices
                                keeping the point's road and nothing else, a
                                two-state outside lets the point go in from
                                every outside state, and the whole forgets
                                the outside's old bit.
      latch_all_complete, NoDup_map_on
                                the listing and counting under it all.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import List Arith Lia Bool PeanoNat ZArith.
Import ListNotations.

Inductive latch_state : Type := open_both | closed_is | closed_isnt.

Definition latch_all : list latch_state := [open_both; closed_is; closed_isnt].

Lemma latch_all_complete : forall s, In s latch_all.
Proof. intros []; simpl; auto. Qed.

Definition never_forgets {X : Type} (f : X -> X) : Prop :=
  forall x y, f x = f y -> x = y.

Fixpoint run {X : Type} (G : X -> X) (n : nat) (x : X) : X :=
  match n with 0 => x | S k => G (run G k x) end.

Lemma NoDup_map_on : forall {A B : Type} (f : A -> B) (l : list A),
  NoDup l -> (forall a b, In a l -> In b l -> f a = f b -> a = b) -> NoDup (map f l).
Proof.
  intros A B f l Hnd. induction Hnd as [| a l Ha Hnd IH]; intros Hinj; simpl;
    constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Hb Hbl]].
    assert (a = b) by (apply Hinj; [left; reflexivity | right; exact Hbl | symmetry; exact Hb]).
    subst. contradiction.
  - apply IH. intros x y Hx Hy. apply Hinj; right; assumption.
Qed.

(* ===================================================================== *)
(** * 1. Along one run *)
(* ===================================================================== *)

Section Runs.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.

(** If a run that never forgets lands where it was at an earlier step, the
    first place it lands again is where it started. *)
Lemma back_to_start : never_forgets G ->
  forall i j x, run G i x = run G (i + j) x -> run G j x = x.
Proof.
  intros Hnf i. induction i as [| i IH]; intros j x H; simpl in *.
  - symmetry. exact H.
  - apply IH. apply Hnf. exact H.
Qed.

(** The point was open at the start and is shut the same way on steps 1
    to N. *)
Definition stays_shut (x0 : latch_state * E) (c : latch_state) (N : nat) : Prop :=
  forall k, 1 <= k <= N -> fst (run G k x0) = c.

(** While the point sits shut, the outside is somewhere new on every step.
    Only the run has to stay shut here: the rule may be broken anywhere
    else in the world. *)
Theorem the_outside_never_repeats_while_shut : never_forgets G ->
  forall x0 c N, fst x0 = open_both -> c <> open_both -> stays_shut x0 c N ->
  forall i j, 1 <= i -> i < j -> j <= N -> snd (run G i x0) <> snd (run G j x0).
Proof.
  intros Hnf x0 c N Hx0 Hc Hst i j Hi Hij HjN Heq.
  assert (Hrun : run G i x0 = run G j x0).
  { pose proof (Hst i ltac:(lia)) as H1. pose proof (Hst j ltac:(lia)) as H2.
    destruct (run G i x0) as [a b], (run G j x0) as [a' b']. simpl in *. subst. reflexivity. }
  replace j with (i + (j - i)) in Hrun by lia.
  apply back_to_start in Hrun; [| exact Hnf].
  pose proof (Hst (j - i) ltac:(lia)) as H3. rewrite Hrun in H3. congruence.
Qed.

(** So a stretch of N shut steps needs N outside states: a room of n
    outside states buys at most n steps of shut. *)
Theorem a_shut_stretch_fits_in_its_room : never_forgets G ->
  forall x0 c N (room : list E), fst x0 = open_both -> c <> open_both ->
  stays_shut x0 c N -> (forall k, 1 <= k <= N -> In (snd (run G k x0)) room) ->
  N <= length room.
Proof.
  intros Hnf x0 c N room Hx0 Hc Hst Hin.
  assert (Hnd : NoDup (map (fun k => snd (run G k x0)) (seq 1 N))).
  { apply NoDup_map_on; [apply seq_NoDup |].
    intros a b Ha Hb Hab. apply in_seq in Ha. apply in_seq in Hb.
    destruct (lt_eq_lt_dec a b) as [[Hlt | Heq] | Hlt]; [| exact Heq |].
    - exfalso. apply (the_outside_never_repeats_while_shut Hnf x0 c N Hx0 Hc Hst a b);
        [lia | lia | lia | exact Hab].
    - exfalso. apply (the_outside_never_repeats_while_shut Hnf x0 c N Hx0 Hc Hst b a);
        [lia | lia | lia | symmetry; exact Hab]. }
  apply NoDup_incl_length with (l' := room) in Hnd.
  - rewrite map_length, seq_length in Hnd. exact Hnd.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [k [Hk Hks]]. subst y.
    apply in_seq in Hks. apply Hin. lia.
Qed.

(** Shut for good: no finite room holds where the outside goes. *)
Theorem shut_for_good_leaves_every_finite_room : never_forgets G ->
  forall x0 c, fst x0 = open_both -> c <> open_both ->
  (forall k, 1 <= k -> fst (run G k x0) = c) ->
  forall room : list E, ~ (forall k, 1 <= k -> In (snd (run G k x0)) room).
Proof.
  intros Hnf x0 c Hx0 Hc Hst room Hall.
  pose proof (a_shut_stretch_fits_in_its_room Hnf x0 c (S (length room)) room Hx0 Hc
    (fun k Hk => Hst k (proj1 Hk)) (fun k Hk => Hall k (proj1 Hk))). lia.
Qed.

(** And it does not merely pass through the room.  However long the run,
    the outside is inside a given room of n states on at most n of its
    steps: it leaves every finite room for good.  "Shrinking somewhere
    else" is no way out: any room of bounded size is a finite room. *)
Theorem shut_for_good_visits_a_room_at_most_its_size :
  forall (Edec : forall a b : E, {a = b} + {a <> b}), never_forgets G ->
  forall x0 c, fst x0 = open_both -> c <> open_both ->
  (forall k, 1 <= k -> fst (run G k x0) = c) ->
  forall (room : list E) T,
  length (filter (fun k => if in_dec Edec (snd (run G k x0)) room then true else false)
                 (seq 1 T)) <= length room.
Proof.
  intros Edec Hnf x0 c Hx0 Hc Hst room T.
  set (ks := filter (fun k => if in_dec Edec (snd (run G k x0)) room then true else false)
                    (seq 1 T)).
  assert (Hks : forall k, In k ks -> 1 <= k /\ In (snd (run G k x0)) room).
  { intros k Hk. unfold ks in Hk. apply filter_In in Hk. destruct Hk as [Hk1 Hk2].
    apply in_seq in Hk1. split; [lia |].
    destruct (in_dec Edec (snd (run G k x0)) room); [assumption | discriminate]. }
  assert (Hnd : NoDup (map (fun k => snd (run G k x0)) ks)).
  { apply NoDup_map_on; [apply NoDup_filter; apply seq_NoDup |].
    intros a b Ha Hb Hab. apply Hks in Ha. apply Hks in Hb.
    destruct (lt_eq_lt_dec a b) as [[Hlt | Heq] | Hlt]; [| exact Heq |].
    - exfalso. apply (the_outside_never_repeats_while_shut Hnf x0 c b Hx0 Hc
        (fun k Hk => Hst k (proj1 Hk)) a b); [lia | lia | lia | exact Hab].
    - exfalso. apply (the_outside_never_repeats_while_shut Hnf x0 c a Hx0 Hc
        (fun k Hk => Hst k (proj1 Hk)) b a); [lia | lia | lia | symmetry; exact Hab]. }
  apply NoDup_incl_length with (l' := room) in Hnd.
  - rewrite map_length in Hnd. exact Hnd.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [k [Hk Hkin]]. subst y.
    apply Hks in Hkin. apply Hkin.
Qed.

(** A size that admits only finitely many outside states below each bound
    grows without bound along a run that is shut for good. *)
Corollary shut_for_good_outgrows_every_bound : never_forgets G ->
  forall (size : E -> nat),
  (forall B, exists room : list E, forall e, size e <= B -> In e room) ->
  forall x0 c, fst x0 = open_both -> c <> open_both ->
  (forall k, 1 <= k -> fst (run G k x0) = c) ->
  forall B, ~ (forall k, 1 <= k -> size (snd (run G k x0)) <= B).
Proof.
  intros Hnf size Hfin x0 c Hx0 Hc Hst B Hb.
  destruct (Hfin B) as [room Hroom].
  apply (shut_for_good_leaves_every_finite_room Hnf x0 c Hx0 Hc Hst room).
  intros k Hk. apply Hroom. apply Hb. exact Hk.
Qed.

(** A finite world that never forgets comes back to where it started,
    within as many steps as it has states.  So a point that shuts in a
    finite world opens again. *)
Theorem a_finite_world_comes_back : forall all : list E, (forall e, In e all) ->
  never_forgets G ->
  forall x0, ~ (forall p, 1 <= p <= 3 * length all -> run G p x0 <> x0).
Proof.
  intros all Hall Hnf x0 Hnot.
  assert (Hnd : NoDup (map (fun k => run G k x0) (seq 0 (S (3 * length all))))).
  { apply NoDup_map_on; [apply seq_NoDup |].
    intros a b Ha Hb Hab. apply in_seq in Ha. apply in_seq in Hb.
    destruct (lt_eq_lt_dec a b) as [[Hlt | Heq] | Hlt]; [| exact Heq |].
    - exfalso. replace b with (a + (b - a)) in Hab by lia.
      apply back_to_start in Hab; [| exact Hnf]. apply (Hnot (b - a)); [lia | exact Hab].
    - exfalso. symmetry in Hab. replace a with (b + (a - b)) in Hab by lia.
      apply back_to_start in Hab; [| exact Hnf]. apply (Hnot (a - b)); [lia | exact Hab]. }
  apply NoDup_incl_length with (l' := list_prod latch_all all) in Hnd.
  - rewrite map_length, seq_length, prod_length in Hnd. simpl in Hnd. lia.
  - intros [s e] _. apply in_prod; [apply latch_all_complete | apply Hall].
Qed.

Corollary in_a_finite_world_a_shut_point_opens_again : forall all : list E,
  (forall e, In e all) -> never_forgets G ->
  forall x0, fst x0 = open_both -> ~ (forall k, 1 <= k -> fst (run G k x0) <> open_both).
Proof.
  intros all Hall Hnf x0 Hx0 Hshut.
  apply (a_finite_world_comes_back all Hall Hnf x0).
  intros p Hp Heq. apply (Hshut p ltac:(lia)). rewrite Heq. exact Hx0.
Qed.

(** The rule, wherever the outside is: once shut, the edge stays shut the
    way it shut. *)
Definition rule_everywhere : Prop :=
  forall s e, s <> open_both -> fst (G (s, e)) = s.

(** Result 4 of ch00_free_alone.v asked the point to go in from every
    outside state.  One shutting is enough: if the rule holds everywhere
    and nothing is forgotten, a single outside state from which the point
    shuts makes the outside endless. *)
Theorem one_shutting_under_the_rule_needs_an_endless_outside :
  never_forgets G -> rule_everywhere ->
  forall e0, fst (G (open_both, e0)) <> open_both ->
  forall all : list E, NoDup all -> ~ (forall e, In e all).
Proof.
  intros Hnf Hrule e0 Hsh all Hnd Hall.
  set (c := fst (G (open_both, e0))) in *.
  set (dom := (open_both, e0) :: map (pair c) all).
  assert (Hdom : NoDup dom).
  { constructor.
    - intro Hin. apply in_map_iff in Hin. destruct Hin as [e [He _]].
      injection He as Hc _. apply Hsh. exact Hc.
    - apply NoDup_map_on; [exact Hnd |]. intros a b _ _ H. injection H. auto. }
  assert (Himg : NoDup (map G dom)).
  { apply NoDup_map_on; [exact Hdom |]. intros a b _ _ H. apply Hnf. exact H. }
  apply NoDup_incl_length with (l' := map (pair c) all) in Himg.
  - unfold dom in Himg. simpl in Himg. rewrite !map_length in Himg. lia.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [Hx Hin]]. subst y.
    apply in_map_iff. exists (snd (G x)). split; [| apply Hall].
    destruct Hin as [Hx0 | Hin].
    + subst x. unfold c. destruct (G (open_both, e0)). reflexivity.
    + apply in_map_iff in Hin. destruct Hin as [e [He _]]. subst x.
      pose proof (Hrule c e Hsh) as Hr. destruct (G (c, e)) as [a b]. simpl in *.
      subst. reflexivity.
Qed.

(** If the move at one outside state obeys the rule and shuts the point,
    the outside writes the road down: on the two roads in, the outside
    ends different.  The only way to shut without writing the road is to
    break the rule for the road that was already shut. *)
Theorem shutting_by_the_rule_writes_the_road : never_forgets G ->
  forall e, fst (G (open_both, e)) <> open_both ->
  (forall s, s <> open_both -> fst (G (s, e)) = s) ->
  snd (G (open_both, e)) <> snd (G (fst (G (open_both, e)), e)).
Proof.
  intros Hnf e Hsh Hrule Heq.
  set (t := fst (G (open_both, e))) in *.
  assert (Hft : fst (G (t, e)) = t) by (apply Hrule; exact Hsh).
  assert (HG : G (open_both, e) = G (t, e)).
  { destruct (G (open_both, e)) as [a b] eqn:E1, (G (t, e)) as [a' b'] eqn:E2.
    simpl in *. subst. reflexivity. }
  apply Hnf in HG. injection HG as Ht. apply Hsh. fold t. rewrite <- Ht. reflexivity.
Qed.

(** If the shut point may switch which way it is shut (breaking "the way
    it shut"), it still needs room: a stretch of N steps shut either way
    fits in a room of n outside states only if N is at most 2 n. *)
Theorem a_stretch_shut_either_way_fits_in_twice_its_room : never_forgets G ->
  forall x0 N (room : list E), fst x0 = open_both ->
  (forall k, 1 <= k <= N -> fst (run G k x0) <> open_both /\ In (snd (run G k x0)) room) ->
  N <= 2 * length room.
Proof.
  intros Hnf x0 N room Hx0 Hin.
  assert (Hnd : NoDup (map (fun k => run G k x0) (seq 1 N))).
  { apply NoDup_map_on; [apply seq_NoDup |].
    intros a b Ha Hb Hab. apply in_seq in Ha. apply in_seq in Hb.
    destruct (lt_eq_lt_dec a b) as [[Hlt | Heq] | Hlt]; [| exact Heq |].
    - exfalso. replace b with (a + (b - a)) in Hab by lia.
      apply back_to_start in Hab; [| exact Hnf].
      apply (proj1 (Hin (b - a) ltac:(lia))). rewrite Hab. exact Hx0.
    - exfalso. symmetry in Hab. replace a with (b + (a - b)) in Hab by lia.
      apply back_to_start in Hab; [| exact Hnf].
      apply (proj1 (Hin (a - b) ltac:(lia))). rewrite Hab. exact Hx0. }
  apply NoDup_incl_length with (l' := list_prod [closed_is; closed_isnt] room) in Hnd.
  - rewrite map_length, seq_length, prod_length in Hnd. simpl in Hnd. lia.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [k [Hk Hks]]. subst y.
    apply in_seq in Hks. destruct (Hin k ltac:(lia)) as [Hs Hr].
    destruct (run G k x0) as [s e]. simpl in Hs, Hr. apply in_prod; [| exact Hr].
    destruct s; [contradiction | left; reflexivity | right; left; reflexivity].
Qed.

End Runs.

(* ===================================================================== *)
(** * 2. The bound is met: a room of n outside states buys exactly n steps *)
(* ===================================================================== *)

(** A cycle through the room: open at 0 shuts, then walks the shut point
    through outside states 0 to n - 1, then opens it at 0 again.  Every
    other state stays put. *)
Definition cyc (n : nat) (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, 0) => (closed_is, 0)
  | (open_both, S e) => (open_both, S e)
  | (closed_is, e) =>
      if S e <? n then (closed_is, S e)
      else if S e =? n then (open_both, 0) else (closed_is, e)
  | (closed_isnt, e) => (closed_isnt, e)
  end.

Lemma cyc_never_forgets : forall n, 1 <= n -> never_forgets (cyc n).
Proof.
  intros n Hn [s e] [t f] H. unfold cyc in H.
  destruct s, t, e, f; cbv beta iota in H;
    repeat match type of H with
    | context [S ?a <? n] => destruct (Nat.ltb_spec (S a) n)
    | context [S ?a =? n] => destruct (Nat.eqb_spec (S a) n)
    end;
    first [ reflexivity | discriminate | (injection H; intros; f_equal; lia)
          | (injection H; intros; lia) | (f_equal; lia) | lia ].
Qed.

Lemma cyc_run : forall n k, k < n -> run (cyc n) (S k) (open_both, 0) = (closed_is, k).
Proof.
  intros n k. induction k as [| k IH]; intros Hk; [reflexivity |].
  change (run (cyc n) (S (S k)) (open_both, 0)) with (cyc n (run (cyc n) (S k) (open_both, 0))).
  rewrite IH by lia. simpl. destruct (S k <? n) eqn:H; [reflexivity |].
  apply Nat.ltb_ge in H. lia.
Qed.

Theorem a_room_of_n_buys_exactly_n_steps : forall n, 1 <= n ->
  never_forgets (cyc n) /\
  stays_shut nat (cyc n) (open_both, 0) closed_is n /\
  (forall k, 1 <= k <= n -> In (snd (run (cyc n) k (open_both, 0))) (seq 0 n)) /\
  run (cyc n) (S n) (open_both, 0) = (open_both, 0).
Proof.
  intros n Hn. split; [apply cyc_never_forgets; exact Hn |]. split; [| split].
  - intros k Hk. destruct k as [| k]; [lia |]. rewrite cyc_run by lia. reflexivity.
  - intros k Hk. destruct k as [| k]; [lia |]. rewrite cyc_run by lia. simpl.
    apply in_seq. lia.
  - change (run (cyc n) (S n) (open_both, 0)) with (cyc n (run (cyc n) n (open_both, 0))).
    destruct n as [| m]; [lia |]. rewrite cyc_run by lia. simpl.
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
Qed.

(** Switching ways, the bound 2 n is met: walk the shut point through the
    room as shut as the point, then again as shut as not the point. *)
Definition cyc2 (n : nat) (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, 0) => (closed_is, 0)
  | (open_both, S e) => (open_both, S e)
  | (closed_is, e) =>
      if S e <? n then (closed_is, S e)
      else if S e =? n then (closed_isnt, 0) else (closed_is, e)
  | (closed_isnt, e) =>
      if S e <? n then (closed_isnt, S e)
      else if S e =? n then (open_both, 0) else (closed_isnt, e)
  end.

Lemma cyc2_never_forgets : forall n, 1 <= n -> never_forgets (cyc2 n).
Proof.
  intros n Hn [s e] [t f] H. unfold cyc2 in H.
  destruct s, t, e, f; cbv beta iota in H;
    repeat match type of H with
    | context [S ?a <? n] => destruct (Nat.ltb_spec (S a) n)
    | context [S ?a =? n] => destruct (Nat.eqb_spec (S a) n)
    end;
    first [ reflexivity | discriminate | (injection H; intros; f_equal; lia)
          | (injection H; intros; lia) | (f_equal; lia) | lia ].
Qed.

Lemma cyc2_run_is : forall n k, k < n -> run (cyc2 n) (S k) (open_both, 0) = (closed_is, k).
Proof.
  intros n k. induction k as [| k IH]; intros Hk; [reflexivity |].
  change (run (cyc2 n) (S (S k)) (open_both, 0)) with (cyc2 n (run (cyc2 n) (S k) (open_both, 0))).
  rewrite IH by lia. simpl. destruct (Nat.ltb_spec (S k) n); [reflexivity | lia].
Qed.

Lemma cyc2_run_isnt : forall n k, 1 <= n -> k < n ->
  run (cyc2 n) (S (n + k)) (open_both, 0) = (closed_isnt, k).
Proof.
  intros n k Hn. induction k as [| k IH]; intros Hk.
  - rewrite Nat.add_0_r.
    change (run (cyc2 n) (S n) (open_both, 0)) with (cyc2 n (run (cyc2 n) n (open_both, 0))).
    destruct n as [| m]; [lia |]. rewrite cyc2_run_is by lia. simpl.
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
  - replace (S (n + S k)) with (S (S (n + k))) by lia.
    change (run (cyc2 n) (S (S (n + k))) (open_both, 0))
      with (cyc2 n (run (cyc2 n) (S (n + k)) (open_both, 0))).
    rewrite IH by lia. simpl. destruct (Nat.ltb_spec (S k) n); [reflexivity | lia].
Qed.

Theorem a_room_of_n_buys_exactly_2n_steps_switching_ways : forall n, 1 <= n ->
  never_forgets (cyc2 n) /\
  (forall k, 1 <= k <= 2 * n -> fst (run (cyc2 n) k (open_both, 0)) <> open_both /\
                               In (snd (run (cyc2 n) k (open_both, 0))) (seq 0 n)) /\
  run (cyc2 n) (S (2 * n)) (open_both, 0) = (open_both, 0).
Proof.
  intros n Hn. split; [apply cyc2_never_forgets; exact Hn |]. split.
  - intros k Hk. destruct k as [| k]; [lia |].
    destruct (Nat.lt_ge_cases k n) as [Hlt | Hge].
    + rewrite cyc2_run_is by lia. simpl. split; [discriminate | apply in_seq; lia].
    + replace (S k) with (S (n + (k - n))) by lia. rewrite cyc2_run_isnt by lia.
      simpl. split; [discriminate | apply in_seq; lia].
  - change (run (cyc2 n) (S (2 * n)) (open_both, 0))
      with (cyc2 n (run (cyc2 n) (2 * n) (open_both, 0))).
    replace (2 * n) with (S (n + (n - 1))) by lia. rewrite cyc2_run_isnt by lia.
    cbv beta iota delta [cyc2].
    destruct (Nat.ltb_spec (S (n - 1)) n); [lia |].
    destruct (Nat.eqb_spec (S (n - 1)) n); [reflexivity | lia].
Qed.

(* ===================================================================== *)
(** * 3. Attempts that escape a reading, checked *)
(* ===================================================================== *)

(** ** 3a. The moment of shutting can leave the outside alone.  The road
    still goes outside, on the other road, and the next step pays. *)
Definition keep0 (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, n) => (closed_is, 2 * n)
  | (closed_is, n) => (closed_is, 2 * n + 1)
  | (closed_isnt, n) => (closed_isnt, n)
  end.

Theorem the_shutting_step_can_leave_the_outside_alone :
  never_forgets keep0 /\ rule_everywhere nat keep0 /\
  (forall e, fst (keep0 (open_both, e)) = closed_is) /\
  keep0 (open_both, 0) = (closed_is, 0) /\ keep0 (closed_is, 0) = (closed_is, 1).
Proof.
  split; [| split; [| split; [| split]]]; try reflexivity.
  - intros [[] n] [[] m] H; simpl in H;
      first [ discriminate | (injection H; intros; f_equal; lia) | (injection H; intros; exfalso; lia) ].
  - intros [] e H; [contradiction | reflexivity | reflexivity].
Qed.

(** ** 3b. The swap.  A clock outside tells the point when; at time 0 the
    point's open and shut trade places.  Along the run from open the
    point shuts and stays shut forever.  The point's part never merges
    anything, and the outside does the same on both roads in: it records
    nothing.  What breaks is the rule: the road that was already shut is
    opened at time 0.  And the clock is endless, as section 1 forces. *)
Definition swap (s : latch_state) : latch_state :=
  match s with open_both => closed_is | closed_is => open_both | closed_isnt => closed_isnt end.

Definition clockswap (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in (if n =? 0 then swap s else s, S n).

Lemma clockswap_run_open : forall k, run clockswap (S k) (open_both, 0) = (closed_is, S k).
Proof. induction k as [| k IH]; [reflexivity |]. simpl in *. rewrite IH. reflexivity. Qed.

Lemma clockswap_run_shut : forall k, run clockswap (S k) (closed_is, 0) = (open_both, S k).
Proof. induction k as [| k IH]; [reflexivity |]. simpl in *. rewrite IH. reflexivity. Qed.

Theorem the_swap_shuts_for_good_and_nothing_outside_records_it :
  never_forgets clockswap /\
  (forall k, 1 <= k -> fst (run clockswap k (open_both, 0)) = closed_is) /\
  (forall s t e, fst (clockswap (s, e)) = fst (clockswap (t, e)) -> s = t) /\
  (forall k, snd (run clockswap k (open_both, 0)) = snd (run clockswap k (closed_is, 0))) /\
  clockswap (closed_is, 0) = (open_both, 1).
Proof.
  split; [| split; [| split; [| split]]].
  - intros [s n] [t m] H. unfold clockswap in H. injection H as Hs Hn. subst m.
    f_equal. destruct (n =? 0); [destruct s, t; simpl in Hs; congruence | exact Hs].
  - intros [| k] Hk; [lia |]. rewrite clockswap_run_open. reflexivity.
  - intros s t e H. unfold clockswap in H. simpl in H.
    destruct (e =? 0); [destruct s, t; simpl in H; congruence | exact H].
  - intros [| k]; [reflexivity |]. rewrite clockswap_run_open, clockswap_run_shut. reflexivity.
  - reflexivity.
Qed.

(** ** 3c. The integers: a world where every state has exactly one past
    and one future, and shut stays shut everywhere.  The point shuts at
    outside state 0 and stays shut.  The open points flow in toward 0
    along the negative numbers, and the shut ones flow out along the
    positive numbers: a belt that never ends either way. *)
Open Scope Z_scope.

Definition conv (x : latch_state * Z) : latch_state * Z :=
  match x with
  | (open_both, z) => if z <? 0 then (open_both, z + 1)
                      else if z =? 0 then (closed_is, 0) else (open_both, z)
  | (closed_is, z) => if 0 <=? z then (closed_is, z + 1) else (closed_is, z)
  | (closed_isnt, z) => (closed_isnt, z)
  end.

Definition conv_back (x : latch_state * Z) : latch_state * Z :=
  match x with
  | (open_both, z) => if z <=? 0 then (open_both, z - 1) else (open_both, z)
  | (closed_is, z) => if z =? 0 then (open_both, 0)
                      else if 0 <? z then (closed_is, z - 1) else (closed_is, z)
  | (closed_isnt, z) => (closed_isnt, z)
  end.

Ltac zcases :=
  repeat match goal with
  | |- context [if ?b then _ else _] => let H := fresh "Hz" in destruct b eqn:H
  end;
  try rewrite Z.ltb_lt in *; try rewrite Z.ltb_ge in *;
  try rewrite Z.leb_le in *; try rewrite Z.leb_gt in *;
  try rewrite Z.eqb_eq in *; try rewrite Z.eqb_neq in *.

Lemma conv_back_conv : forall x, conv_back (conv x) = x.
Proof.
  intros [[] z]; unfold conv; zcases; unfold conv_back; zcases;
    try (f_equal; lia); try lia.
Qed.

Lemma conv_conv_back : forall y, conv (conv_back y) = y.
Proof.
  intros [[] z]; unfold conv_back; zcases; unfold conv; zcases;
    try (f_equal; lia); try lia.
Qed.

Lemma conv_run : forall k : nat, run conv (S k) (open_both, 0) = (closed_is, Z.of_nat k).
Proof.
  induction k as [| k IH]; [reflexivity |].
  change (run conv (S (S k)) (open_both, 0)) with (conv (run conv (S k) (open_both, 0))).
  rewrite IH. unfold conv. zcases; [f_equal; lia | lia].
Qed.

Theorem on_the_integers_it_shuts_for_good_with_every_state_one_past :
  never_forgets conv /\ (forall y, exists x, conv x = y) /\
  rule_everywhere Z conv /\
  (forall k : nat, (1 <= k)%nat -> fst (run conv k (open_both, 0)) = closed_is) /\
  (forall room : list Z, ~ (forall k : nat, (1 <= k)%nat ->
                                In (snd (run conv k (open_both, 0))) room)).
Proof.
  assert (Hnf : never_forgets conv).
  { intros x y H. rewrite <- (conv_back_conv x), <- (conv_back_conv y), H. reflexivity. }
  assert (Hst : forall k : nat, (1 <= k)%nat -> fst (run conv k (open_both, 0)) = closed_is).
  { intros [| k] Hk; [lia |]. rewrite conv_run. reflexivity. }
  split; [exact Hnf |]. split; [| split; [| split; [exact Hst |]]].
  - intros y. exists (conv_back y). apply conv_conv_back.
  - intros [] z H; [contradiction | |]; unfold conv; zcases; reflexivity.
  - apply (shut_for_good_leaves_every_finite_room Z conv Hnf (open_both, 0) closed_is);
      [reflexivity | discriminate | exact Hst].
Qed.

Close Scope Z_scope.

(** With every state having a past, the point cannot go in from every
    outside state: something has to land on open, and nothing would. *)
Theorem with_every_state_a_past_going_in_everywhere_fails :
  forall (E : Type) (G : latch_state * E -> latch_state * E) (e0 : E),
  (forall y, exists x, G x = y) -> ~ (forall x, fst (G x) <> open_both).
Proof.
  intros E G e0 Hon Hall. destruct (Hon (open_both, e0)) as [x Hx].
  apply (Hall x). rewrite Hx. reflexivity.
Qed.

(** ** 3d. A belt that is already endless.  The outside is an endless
    tape; every outside state is the same kind of thing and nothing about
    it grows.  Shutting pushes the road onto the near end and moves the
    rest along.  Two tapes are the same when they agree cell by cell
    (Coq's standard library cannot otherwise identify two functions). *)
Definition tape := nat -> bool.

Definition push (b : bool) (t : tape) : tape :=
  fun n => match n with 0 => b | S m => t m end.

Definition belt (x : latch_state * tape) : latch_state * tape :=
  match x with
  | (open_both, t) => (closed_is, push true t)
  | (closed_is, t) => (closed_is, push false t)
  | (closed_isnt, t) => (closed_isnt, t)
  end.

Definition same (x y : latch_state * tape) : Prop :=
  fst x = fst y /\ forall n, snd x n = snd y n.

Theorem the_belt_shuts_and_never_forgets_cell_by_cell :
  (forall x y, same (belt x) (belt y) -> same x y) /\
  (forall x y, same x y -> same (belt x) (belt y)) /\
  (forall t, fst (belt (open_both, t)) = closed_is) /\ rule_everywhere tape belt.
Proof.
  split; [| split; [| split]].
  - intros [[] t] [[] u] [Hs Ht]; simpl in Hs; try discriminate.
    + split; [reflexivity |]. intro n. exact (Ht (S n)).
    + specialize (Ht 0). simpl in Ht. discriminate.
    + specialize (Ht 0). simpl in Ht. discriminate.
    + split; [reflexivity |]. intro n. exact (Ht (S n)).
    + split; [reflexivity | exact Ht].
  - intros [[] t] [[] u] [Hs Ht]; simpl in Hs; try discriminate;
      split; try reflexivity; intros [| n]; simpl; auto.
  - intro t. reflexivity.
  - intros [] t H; [contradiction | reflexivity | reflexivity].
Qed.

(* ===================================================================== *)
(** * 4. Other meanings of "nothing is lost" *)
(* ===================================================================== *)

(** ** 4a. "Nothing comes from nowhere": every state has a past, but two
    may share one.  The point goes in, stays shut, and the outside never
    moves.  The open points at higher outside states slide down to fill
    the gap: the hotel's trick, used to hide a merge. *)
Definition slide (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, 0) => (closed_is, 0)
  | (open_both, S n) => (open_both, n)
  | (closed_is, n) => (closed_is, n)
  | (closed_isnt, n) => (closed_isnt, n)
  end.

Theorem every_state_a_past_is_not_enough :
  (forall y, exists x, slide x = y) /\ rule_everywhere nat slide /\
  (forall k, 1 <= k -> run slide k (open_both, 0) = (closed_is, 0)) /\
  slide (open_both, 0) = slide (closed_is, 0).
Proof.
  split; [| split; [| split]].
  - intros [[] n]; [exists (open_both, S n) | exists (closed_is, n) | exists (closed_isnt, n)];
      reflexivity.
  - intros [] n H; [contradiction | reflexivity | reflexivity].
  - intros [| k] Hk; [lia |]. induction k as [| k IH]; [reflexivity |].
    simpl in *. rewrite IH by lia. reflexivity.
  - reflexivity.
Qed.

(** ** 4b. The world may stop.  A step that is undefined for some states
    and never lands two states on one.  The point alone shuts, and then
    nothing more happens.  Shut stays shut only because there is no more
    time: the step from shut is not defined.  (Its only defined moves
    obey the rule.) *)
Definition stop_step (s : latch_state) : option latch_state :=
  match s with
  | open_both => Some closed_is
  | closed_is => None
  | closed_isnt => Some closed_isnt
  end.

Theorem if_the_world_can_stop_the_point_alone_shuts_for_free :
  (forall s t u, stop_step s = Some u -> stop_step t = Some u -> s = t) /\
  stop_step open_both = Some closed_is /\
  (forall s u, s <> open_both -> stop_step s = Some u -> u = s) /\
  stop_step closed_is = None.
Proof.
  split; [| split; [reflexivity | split; [| reflexivity]]].
  - intros [] [] u H1 H2; simpl in *; congruence.
  - intros [] u H1 H2; simpl in *; congruence.
Qed.

(** ** 4c. Only the point's road is kept.  The step may forget the
    outside's own old state but never the point's road.  Then a finite
    outside of two states is enough for the point to go in from every
    outside state: result 4 of ch00_free_alone.v breaks.  What was lost is
    the outside's old bit, so the merge has only moved outside. *)
Definition overwrite (x : latch_state * bool) : latch_state * bool :=
  match x with
  | (open_both, _) => (closed_is, true)
  | (closed_is, _) => (closed_is, false)
  | (closed_isnt, b) => (closed_isnt, b)
  end.

Theorem keeping_only_the_road_a_finite_outside_suffices :
  (forall x y, overwrite x = overwrite y -> fst x = fst y) /\
  (forall e, fst (overwrite (open_both, e)) = closed_is) /\
  rule_everywhere bool overwrite /\
  overwrite (open_both, true) = overwrite (open_both, false) /\
  ~ never_forgets overwrite.
Proof.
  split; [| split; [| split; [| split]]].
  - intros [[] a] [[] b] H; simpl in *; congruence.
  - intro e. reflexivity.
  - intros [] e H; [contradiction | reflexivity | reflexivity].
  - reflexivity.
  - intro Hnf. specialize (Hnf (open_both, true) (open_both, false) eq_refl). discriminate.
Qed.

(** * Every result, checked *)
Print Assumptions latch_all_complete.
Print Assumptions NoDup_map_on.
Print Assumptions back_to_start.
Print Assumptions the_outside_never_repeats_while_shut.
Print Assumptions a_shut_stretch_fits_in_its_room.
Print Assumptions shut_for_good_leaves_every_finite_room.
Print Assumptions shut_for_good_visits_a_room_at_most_its_size.
Print Assumptions shut_for_good_outgrows_every_bound.
Print Assumptions a_finite_world_comes_back.
Print Assumptions in_a_finite_world_a_shut_point_opens_again.
Print Assumptions one_shutting_under_the_rule_needs_an_endless_outside.
Print Assumptions shutting_by_the_rule_writes_the_road.
Print Assumptions a_stretch_shut_either_way_fits_in_twice_its_room.
Print Assumptions cyc_never_forgets.
Print Assumptions cyc_run.
Print Assumptions a_room_of_n_buys_exactly_n_steps.
Print Assumptions cyc2_never_forgets.
Print Assumptions cyc2_run_is.
Print Assumptions cyc2_run_isnt.
Print Assumptions a_room_of_n_buys_exactly_2n_steps_switching_ways.
Print Assumptions the_shutting_step_can_leave_the_outside_alone.
Print Assumptions clockswap_run_open.
Print Assumptions clockswap_run_shut.
Print Assumptions the_swap_shuts_for_good_and_nothing_outside_records_it.
Print Assumptions conv_back_conv.
Print Assumptions conv_conv_back.
Print Assumptions conv_run.
Print Assumptions on_the_integers_it_shuts_for_good_with_every_state_one_past.
Print Assumptions with_every_state_a_past_going_in_everywhere_fails.
Print Assumptions the_belt_shuts_and_never_forgets_cell_by_cell.
Print Assumptions every_state_a_past_is_not_enough.
Print Assumptions if_the_world_can_stop_the_point_alone_shuts_for_free.
Print Assumptions keeping_only_the_road_a_finite_outside_suffices.
