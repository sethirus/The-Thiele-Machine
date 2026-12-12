(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be (latch_state) are restated word for
   word from ch00_the_point.v. *)
(** Shutting the point for free, tried with odds in place of one known
    state.

    Taken as given, and stated below as definitions: the point's three ways
    to be ([latch_state]); never forgetting, no two states landing on one
    ([never_forgets]); possibilities, a list of the states the world might
    be in; odds as whole-number weights; a step made of odds that loses
    nothing on average, each state sending out all its weight and receiving
    exactly as much as it sends (doubly stochastic, [receives] and
    [sends]).  The outside doesn't know the road when the start is every
    pairing of a possible point with a possible outside.

    1.  Possibilities.
      possibilities_multiply_to_at_least_the_whole
                                after a step that never forgets, the
                                possible points times the possible outsides
                                is at least the number of states the world
                                might have been in.
      shut_for_sure_the_outside_tells_the_whole_past
                                when the point ends shut for sure, the
                                outside alone tells which state the world
                                was in.
      from_a_start_the_outside_does_not_know_shut_multiplies_the_outside
                                from a start where the outside doesn't know
                                the road, the point ending shut for sure
                                multiplies the outside's possibilities by
                                the point's.
      a_history_never_forgets   steps one after another that never forget
                                are one step that never forgets.
      when_the_outside_holds_the_road_shutting_is_free,
      a_correlated_start_shuts_with_no_new_outside
                                when the outside already holds the road, the
                                point shuts and the outside is never
                                touched.  The move is a swap that would open
                                a shut point off the road the outside
                                expects.
      no_history_makes_the_link_for_free
                                that link isn't free: from a blank outside,
                                any history that never forgets and leaves
                                the point shut for sure leaves the outside
                                with at least two possibilities.

    2.  A step made of odds, nothing lost on average.
      nothing_lost_on_average_never_narrows_the_possibilities
                                odds like that can spread the possibilities
                                but never narrow them.
      a_room_that_keeps_its_weight_lets_nothing_in
                                a room that keeps all of its own weight lets
                                nothing in from outside it.
      odds_shut_for_sure_the_outside_holds_the_whole
                                from a start where the outside doesn't know
                                the road, odds that leave the point shut for
                                sure leave the outside at least the point's
                                possibilities times its own.
      odds_under_the_rule_never_shut_with_a_finite_outside
                                beside a finite outside, under the rule (a
                                shut state's weight stays shut the same
                                way), no open state sends any weight to a
                                shut one: the point never shuts, not even by
                                chance.
      alone_with_odds_and_the_rule_it_never_shuts
                                the point alone, under the rule, stays open
                                for sure.
      shut_for_sure_the_outside_has_the_odds_of_the_whole
                                after a reshuffle that leaves the point shut
                                for sure, the outside's odds are the whole's
                                odds before, in another order, so any
                                measure of uncertainty that looks only at
                                the odds gives the outside after what it
                                gave the whole before.

    3.  Uncertainty measured some other way.  These worlds don't keep the
        rule: each one sends a shut state back to open, so none of them is
        the book's point.
      the_point_gets_likelier_shut_and_the_outside_is_untouched,
      guess_step_reopens        a reshuffle that never forgets makes the
                                point's best guess right more often and
                                leaves the outside's odds as they were.  It
                                sends shut as not the point back to open.
      both_parts_get_easier_to_guess, both_step_reopens
                                a reshuffle that makes both parts easier to
                                guess at once.  It sends shut as not the
                                point back to open.
      both_parts_more_concentrated_by_collision, coll_step_reopens
                                both parts more concentrated by the chance
                                that two looks agree.  It sends shut as not
                                the point back to open.
      swap_at_0_reopens         the swap that shuts for free when the
                                outside holds the road sends shut as the
                                point back to open.
      NoDup_map_on, NoDup_app_disj, NoDup_prod, sumL_app, sumL_perm,
      sumL_le, sumL_ext, sumL_const, sumL_plus, sumL_swap, sumL_zero_each,
      split_all, sum_over_part, Permutation_filter_, all_states_nodup,
      all_states_complete, zero_lane_on, zero_lane
                                the counting under it all.

    Every result, and every lemma on the way, is printed with its
    assumptions at the end. *)

From Coq Require Import List Arith Lia Bool PeanoNat Permutation.
Import ListNotations.

Inductive latch_state : Type := open_both | closed_is | closed_isnt.

Definition latch_eq_dec : forall a b : latch_state, {a = b} + {a <> b}.
Proof. decide equality. Defined.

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

Lemma NoDup_app_disj : forall {X : Type} (l1 l2 : list X),
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1 H2 Hd. induction H1 as [| x l Hx Hnd IH]; simpl; [exact H2 |].
  constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [contradiction |].
    apply (Hd x); [left; reflexivity | exact Hin].
  - apply IH. intros y Hy1 Hy2. apply (Hd y); [right; exact Hy1 | exact Hy2].
Qed.

Lemma NoDup_prod : forall {A B : Type} (la : list A) (lb : list B),
  NoDup la -> NoDup lb -> NoDup (list_prod la lb).
Proof.
  intros A B la lb Ha Hb. induction Ha as [| a la Ha Hnd IH]; simpl; [constructor |].
  apply NoDup_app_disj.
  - apply NoDup_map_on; [exact Hb |]. intros x y _ _ H. injection H. auto.
  - exact IH.
  - intros [a' b'] H1 H2. apply in_map_iff in H1. destruct H1 as [y [Hy _]].
    injection Hy as <- _. apply in_prod_iff in H2. destruct H2. contradiction.
Qed.

(* ===================================================================== *)
(** * 1. Possibilities *)
(* ===================================================================== *)

Section Possibilities.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.

(** S lists the states the world might be in.  After a step that never
    forgets, the possible points times the possible outsides is at least
    the number of states the world might have been in. *)
Theorem possibilities_multiply_to_at_least_the_whole : never_forgets G ->
  forall (S : list (latch_state * E)) (LP : list latch_state) (LE : list E),
  NoDup S -> (forall x, In x S -> In (fst (G x)) LP /\ In (snd (G x)) LE) ->
  length S <= length LP * length LE.
Proof.
  intros Hnf S LP LE HS Hin.
  assert (Hnd : NoDup (map G S)).
  { apply NoDup_map_on; [exact HS |]. intros a b _ _ H. apply Hnf. exact H. }
  apply NoDup_incl_length with (l' := list_prod LP LE) in Hnd.
  - rewrite map_length, prod_length in Hnd. exact Hnd.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [Hx HxS]]. subst y.
    destruct (Hin x HxS) as [H1 H2]. destruct (G x) as [a b]. apply in_prod; assumption.
Qed.

(** When the point ends shut for sure, the outside alone tells the whole
    state the world was in: it holds a copy of everything. *)
Theorem shut_for_sure_the_outside_tells_the_whole_past : never_forgets G ->
  forall (S : list (latch_state * E)) c, (forall x, In x S -> fst (G x) = c) ->
  forall w z, In w S -> In z S -> snd (G w) = snd (G z) -> w = z.
Proof.
  intros Hnf S c Hc x y Hx Hy Hs. apply Hnf.
  pose proof (Hc x Hx) as H1. pose proof (Hc y Hy) as H2.
  destruct (G x) as [a b], (G y) as [a' b']. simpl in *. subst. reflexivity.
Qed.

(** If the outside does not already tell the road (the start is every pairing
    of a possible point with a possible outside), the point ending shut
    for sure multiplies the outside's possibilities by the point's. *)
Theorem from_a_start_the_outside_does_not_know_shut_multiplies_the_outside :
  never_forgets G -> forall (A : list latch_state) (B LE : list E) c,
  NoDup A -> NoDup B ->
  (forall x, In x (list_prod A B) -> fst (G x) = c /\ In (snd (G x)) LE) ->
  length A * length B <= length LE.
Proof.
  intros Hnf A B LE c HA HB Hin.
  pose proof (possibilities_multiply_to_at_least_the_whole Hnf (list_prod A B) [c] LE
                (NoDup_prod A B HA HB)) as H.
  rewrite prod_length in H. simpl in H. rewrite Nat.add_0_r in H. apply H.
  intros x Hx. destruct (Hin x Hx) as [H1 H2]. rewrite H1. split; [left; reflexivity | exact H2].
Qed.

End Possibilities.

(** Steps one after another are one step, and it never forgets if each
    does.  So the counting holds over a whole history. *)
Lemma a_history_never_forgets : forall {X : Type} (G : X -> X),
  never_forgets G -> forall N, never_forgets (run G N).
Proof.
  intros X G Hnf N. induction N as [| N IH]; intros x y H; simpl in H; [exact H |].
  apply IH. apply Hnf. exact H.
Qed.

(** ** The way out: the outside already holds the road.  If the outside's
    state tells which road the point is on, the point shuts and the outside
    is never touched.  This is the counterexample to "the outside's
    possibilities must rise".  The move is a swap: for any outside state,
    it would open a shut point if the point were not on the road the
    outside expects. *)
Section OutsideKnows.

Variable E : Type.
Variable road : E -> latch_state.
Variable c : latch_state.

Definition trade (s : latch_state) (e : E) : latch_state :=
  if latch_eq_dec s (road e) then c else if latch_eq_dec s c then road e else s.

Definition knows (x : latch_state * E) : latch_state * E := (trade (fst x) (snd x), snd x).

Theorem when_the_outside_holds_the_road_shutting_is_free :
  never_forgets knows /\ (forall x, snd (knows x) = snd x) /\
  (forall e, knows (road e, e) = (c, e)) /\
  (forall e, road e <> c -> knows (c, e) = (road e, e)).
Proof.
  split; [| split; [| split]].
  - intros [s e] [t f] H. unfold knows, trade in H. simpl in H. injection H as Hs He. subst f.
    f_equal.
    destruct (latch_eq_dec s (road e)), (latch_eq_dec t (road e)), (latch_eq_dec s c),
      (latch_eq_dec t c); subst; congruence.
  - intros [s e]. reflexivity.
  - intro e. unfold knows, trade. simpl. destruct (latch_eq_dec (road e) (road e)); [reflexivity | congruence].
  - intros e Hne. unfold knows, trade. simpl.
    destruct (latch_eq_dec c (road e)); [congruence |].
    destruct (latch_eq_dec c c); [reflexivity | congruence].
Qed.

End OutsideKnows.

(** The smallest case, checked: the point is open with the outside at 0,
    or shut with the outside at 1, and nothing else.  After the swap at 0
    the point is shut for sure and the outside's possibilities, and its
    odds if both cases are even, are exactly what they were. *)
Definition swap_at_0 (x : latch_state * nat) : latch_state * nat :=
  match x with
  | (open_both, 0) => (closed_is, 0)
  | (closed_is, 0) => (open_both, 0)
  | _ => x
  end.

Theorem a_correlated_start_shuts_with_no_new_outside :
  never_forgets swap_at_0 /\
  map swap_at_0 [(open_both, 0); (closed_is, 1)] = [(closed_is, 0); (closed_is, 1)] /\
  map snd (map swap_at_0 [(open_both, 0); (closed_is, 1)]) = map snd [(open_both, 0); (closed_is, 1)].
Proof.
  split; [| split; reflexivity].
  intros [[] [| a]] [[] [| b]] H; simpl in H; try discriminate; congruence.
Qed.

(** The link was not free.  Making it from a start where the outside did
    not know the road (each point with the one blank outside state 0) is
    itself a never-forgetting history; whatever it does, once the point is
    shut for sure the outside has at least two possibilities: the bound of
    the theorem above, which no history escapes. *)
Corollary no_history_makes_the_link_for_free :
  forall (G : latch_state * nat -> latch_state * nat) N (LE : list nat),
  never_forgets G ->
  (forall x, In x (list_prod [open_both; closed_is] [0]) ->
     fst (run G N x) = closed_is /\ In (snd (run G N x)) LE) ->
  2 <= length LE.
Proof.
  intros G N LE Hnf Hin.
  pose proof (from_a_start_the_outside_does_not_know_shut_multiplies_the_outside nat (run G N)
    (a_history_never_forgets G Hnf N) [open_both; closed_is] [0] LE closed_is) as H.
  simpl in H. apply H; [| constructor; [intros [] | constructor] | exact Hin].
  constructor; [intros [H1 | []]; discriminate | constructor; [intros [] | constructor]].
Qed.

(* ===================================================================== *)
(** * 2. A step made of odds, nothing lost on average *)
(* ===================================================================== *)

Fixpoint sumL {A : Type} (f : A -> nat) (l : list A) : nat :=
  match l with [] => 0 | a :: r => f a + sumL f r end.

Lemma sumL_app : forall {A} (f : A -> nat) l1 l2, sumL f (l1 ++ l2) = sumL f l1 + sumL f l2.
Proof. intros A f l1 l2. induction l1; simpl; [reflexivity | rewrite IHl1; lia]. Qed.

Lemma sumL_perm : forall {A} (f : A -> nat) l1 l2, Permutation l1 l2 -> sumL f l1 = sumL f l2.
Proof. intros A f l1 l2 H. induction H; simpl; lia. Qed.

Lemma sumL_le : forall {A} (f g : A -> nat) l, (forall a, In a l -> f a <= g a) -> sumL f l <= sumL g l.
Proof.
  intros A f g l H. induction l as [| a l IH]; simpl; [lia |].
  pose proof (H a (or_introl eq_refl)). assert (sumL f l <= sumL g l) by (apply IH; intros; apply H; right; auto).
  lia.
Qed.

Lemma sumL_ext : forall {A} (f g : A -> nat) l, (forall a, In a l -> f a = g a) -> sumL f l = sumL g l.
Proof.
  intros A f g l H. induction l as [| a l IH]; simpl; [reflexivity |].
  rewrite (H a (or_introl eq_refl)). rewrite IH; [reflexivity |]. intros; apply H; right; auto.
Qed.

Lemma sumL_const : forall {A} (N : nat) (l : list A), sumL (fun _ => N) l = length l * N.
Proof. intros A N l. induction l; simpl; lia. Qed.

Lemma sumL_plus : forall {A} (f g : A -> nat) l, sumL (fun a => f a + g a) l = sumL f l + sumL g l.
Proof. intros A f g l. induction l; simpl; lia. Qed.

Lemma sumL_swap : forall {A B} (F : A -> B -> nat) (l1 : list A) (l2 : list B),
  sumL (fun a => sumL (fun b => F a b) l2) l1 = sumL (fun b => sumL (fun a => F a b) l1) l2.
Proof.
  intros A B F l1 l2. induction l1 as [| a l1 IH]; simpl.
  - induction l2; simpl; lia.
  - rewrite IH. rewrite <- sumL_plus. reflexivity.
Qed.

Lemma sumL_zero_each : forall {A} (f : A -> nat) l, sumL f l = 0 -> forall a, In a l -> f a = 0.
Proof.
  intros A f l H a Ha. induction l as [| b l IH]; [contradiction |]. simpl in H.
  destruct Ha as [<- | Ha]; [lia | apply IH; [lia | exact Ha]].
Qed.

Section DoublyStochastic.

Variable X : Type.
Variable Xdec : forall a b : X, {a = b} + {a <> b}.
Variable all : list X.
Hypothesis all_nodup : NoDup all.
Hypothesis all_complete : forall x, In x all.

(** M j k is the weight going from state k to state j, out of N. *)
Variable M : X -> X -> nat.
Variable N : nat.
Hypothesis N_pos : 0 < N.
Hypothesis receives : forall j, sumL (fun k => M j k) all = N.
Hypothesis sends : forall k, sumL (fun j => M j k) all = N.

Definition outside_of (T : list X) : list X :=
  filter (fun x => if in_dec Xdec x T then false else true) all.

Lemma split_all : forall T, NoDup T -> Permutation all (T ++ outside_of T).
Proof.
  intros T HT. apply NoDup_Permutation; [exact all_nodup | |].
  - apply NoDup_app_disj; [exact HT | apply NoDup_filter; exact all_nodup |].
    intros x H1 H2. unfold outside_of in H2. apply filter_In in H2. destruct H2 as [_ H2].
    destruct (in_dec Xdec x T); [discriminate | contradiction].
  - intros x. split; intro H.
    + apply in_or_app. destruct (in_dec Xdec x T) as [Hin | Hnin]; [left; exact Hin |].
      right. unfold outside_of. apply filter_In. split; [exact H |].
      destruct (in_dec Xdec x T); [contradiction | reflexivity].
    + apply all_complete.
Qed.

Lemma sum_over_part : forall (f : X -> nat) T, NoDup T ->
  sumL f all = sumL f T + sumL f (outside_of T).
Proof. intros f T HT. rewrite (sumL_perm f _ _ (split_all T HT)). apply sumL_app. Qed.

(** Every list that holds each state the world might reach is at least as
    long as the list of states it might have started in.  Odds that lose
    nothing on average can spread the possibilities but never narrow them. *)
Theorem nothing_lost_on_average_never_narrows_the_possibilities :
  forall S L : list X, NoDup S ->
  (forall k j, In k S -> 0 < M j k -> In j L) -> length S <= length L.
Proof.
  intros S L HS HL.
  set (T := nodup Xdec L).
  assert (HT : NoDup T) by apply NoDup_nodup.
  assert (HTL : length T <= length L).
  { apply NoDup_incl_length; [exact HT |]. intros x Hx. apply nodup_In in Hx. exact Hx. }
  assert (Hreach : forall k j, In k S -> 0 < M j k -> In j T).
  { intros k j Hk Hj. apply nodup_In. eapply HL; eauto. }
  assert (Hcol : forall k, In k S -> sumL (fun j => M j k) T = N).
  { intros k Hk. rewrite <- (sends k). rewrite (sum_over_part (fun j => M j k) T HT).
    assert (H0 : sumL (fun j => M j k) (outside_of T) = 0).
    { transitivity (sumL (fun _ => 0) (outside_of T)); [| rewrite sumL_const; lia].
      apply sumL_ext. intros j Hj. unfold outside_of in Hj. apply filter_In in Hj.
      destruct Hj as [_ Hj]. destruct (in_dec Xdec j T) as [Hin | Hnin]; [discriminate |].
      destruct (M j k) eqn:Em; [reflexivity |].
      exfalso. apply Hnin. apply (Hreach k j Hk). lia. }
    lia. }
  assert (Hrow : forall j, sumL (fun k => M j k) S <= N).
  { intro j. rewrite <- (receives j). rewrite (sum_over_part (fun k => M j k) S HS). lia. }
  assert (H1 : sumL (fun k => sumL (fun j => M j k) T) S = length S * N).
  { rewrite <- sumL_const. apply sumL_ext. exact Hcol. }
  assert (H2 : sumL (fun j => sumL (fun k => M j k) S) T <= length T * N).
  { rewrite <- sumL_const. apply sumL_le. intros j _. apply Hrow. }
  assert (Hsw : sumL (fun k => sumL (fun j => M j k) T) S =
                sumL (fun j => sumL (fun k => M j k) S) T)
    by exact (sumL_swap (fun k j => M j k) S T).
  assert (H3 : length S * N <= length T * N) by lia.
  apply Nat.mul_le_mono_pos_r in H3; [lia | exact N_pos].
Qed.

(** A room that keeps all of its own weight, in a world that loses nothing
    on average, is sealed: nothing from outside the room ever gets in. *)
Theorem a_room_that_keeps_its_weight_lets_nothing_in :
  forall T : list X, NoDup T ->
  (forall x y, In x T -> 0 < M y x -> In y T) ->
  forall y x, In y T -> ~ In x T -> M y x = 0.
Proof.
  intros T HT Hclosed y x Hy Hx.
  (* weight into the room from inside the room, column by column *)
  assert (Hin : forall x', In x' T -> sumL (fun y' => M y' x') T = N).
  { intros x' Hx'. rewrite <- (sends x'). rewrite (sum_over_part (fun y' => M y' x') T HT).
    assert (H0 : sumL (fun y' => M y' x') (outside_of T) = 0).
    { transitivity (sumL (fun _ => 0) (outside_of T)); [| rewrite sumL_const; lia].
      apply sumL_ext. intros y' Hy'. unfold outside_of in Hy'. apply filter_In in Hy'.
      destruct Hy' as [_ Hy']. destruct (in_dec Xdec y' T) as [Hi | Hni]; [discriminate |].
      destruct (M y' x') eqn:Em; [reflexivity |].
      exfalso. apply Hni. apply (Hclosed x' y' Hx'). lia. }
    lia. }
  (* total weight into the room *)
  assert (Hrows : sumL (fun y' => sumL (fun x' => M y' x') all) T = length T * N).
  { rewrite <- sumL_const. apply sumL_ext. intros; apply receives. }
  assert (Hsplit : sumL (fun y' => sumL (fun x' => M y' x') all) T =
                   sumL (fun y' => sumL (fun x' => M y' x') T) T +
                   sumL (fun y' => sumL (fun x' => M y' x') (outside_of T)) T).
  { rewrite <- sumL_plus. apply sumL_ext. intros y' _. apply sum_over_part. exact HT. }
  assert (Hinside : sumL (fun y' => sumL (fun x' => M y' x') T) T = length T * N).
  { rewrite (sumL_swap (fun y' x' => M y' x') T T). rewrite <- sumL_const.
    apply sumL_ext. exact Hin. }
  assert (Hzero : sumL (fun y' => sumL (fun x' => M y' x') (outside_of T)) T = 0) by lia.
  pose proof (sumL_zero_each _ T Hzero y Hy) as Hy0.
  apply (sumL_zero_each _ _ Hy0). unfold outside_of. apply filter_In.
  split; [apply all_complete |]. destruct (in_dec Xdec x T); [contradiction | reflexivity].
Qed.

End DoublyStochastic.

(** The point and an outside, with odds.  If after the step the point is
    shut for sure, every state the world might reach has that point, so the
    outside's possibilities are at least the whole's possibilities before.
    From a start where the outside does not know the road, that is the
    point's possibilities times the outside's. *)
Theorem odds_shut_for_sure_the_outside_holds_the_whole :
  forall (E : Type) (Edec : forall a b : E, {a = b} + {a <> b})
         (all : list (latch_state * E)),
  NoDup all -> (forall x, In x all) ->
  forall (M : latch_state * E -> latch_state * E -> nat) N, 0 < N ->
  (forall j, sumL (fun k => M j k) all = N) -> (forall k, sumL (fun j => M j k) all = N) ->
  forall (A : list latch_state) (B LE : list E) c, NoDup A -> NoDup B ->
  (forall k j, In k (list_prod A B) -> 0 < M j k -> fst j = c /\ In (snd j) LE) ->
  length A * length B <= length LE.
Proof.
  intros E Edec all Hnd Hall M N HN Hr Hc A B LE c HA HB Hreach.
  assert (Xdec : forall a b : latch_state * E, {a = b} + {a <> b}).
  { intros [a1 b1] [a2 b2]. destruct (latch_eq_dec a1 a2), (Edec b1 b2); subst;
      [left; reflexivity | right; congruence | right; congruence | right; congruence]. }
  pose proof (nothing_lost_on_average_never_narrows_the_possibilities _ Xdec all Hnd Hall M N HN Hr Hc
                (list_prod A B) (map (pair c) LE) (NoDup_prod A B HA HB)) as H.
  rewrite prod_length, map_length in H. apply H.
  intros k j Hk Hj. destruct (Hreach k j Hk Hj) as [H1 H2]. apply in_map_iff.
  exists (snd j). split; [destruct j; simpl in *; subst; reflexivity | exact H2].
Qed.

(** The point and a finite outside, with odds that lose nothing on
    average, under the rule wherever the outside is (all the weight of a
    shut state stays shut the same way): no open state ever sends any
    weight to a shut one.  The point never shuts, not even by chance. *)
Theorem odds_under_the_rule_never_shut_with_a_finite_outside :
  forall (E : Type) (Edec : forall a b : E, {a = b} + {a <> b})
         (allE : list E) (all : list (latch_state * E)),
  NoDup allE -> (forall e, In e allE) -> NoDup all -> (forall x, In x all) ->
  forall (M : latch_state * E -> latch_state * E -> nat) N,
  (forall j, sumL (fun k => M j k) all = N) -> (forall k, sumL (fun j => M j k) all = N) ->
  forall c, c <> open_both ->
  (forall e y, 0 < M y (c, e) -> fst y = c) ->
  forall e0 e, M (c, e) (open_both, e0) = 0.
Proof.
  intros E Edec allE all HEn HEc Hn Hc M N Hr Hs c Hco Hrule e0 e.
  assert (Xdec : forall a b : latch_state * E, {a = b} + {a <> b}).
  { intros [a1 b1] [a2 b2]. destruct (latch_eq_dec a1 a2), (Edec b1 b2); subst;
      [left; reflexivity | right; congruence | right; congruence | right; congruence]. }
  destruct (Nat.eq_dec N 0) as [HN0 | HN].
  { subst N. apply (sumL_zero_each (fun j => M j (open_both, e0)) all (Hs (open_both, e0))).
    apply Hc. }
  apply (a_room_that_keeps_its_weight_lets_nothing_in _ Xdec all Hn Hc M N ltac:(lia) Hr Hs
           (map (pair c) allE)).
  - apply NoDup_map_on; [exact HEn |]. intros a b _ _ H. injection H. auto.
  - intros x y Hx Hy. apply in_map_iff in Hx. destruct Hx as [e' [<- _]].
    pose proof (Hrule e' y Hy) as Hf. apply in_map_iff. exists (snd y).
    split; [destruct y; simpl in *; subst; reflexivity | apply HEc].
  - apply in_map_iff. exists e. split; [reflexivity | apply HEc].
  - intro H. apply in_map_iff in H. destruct H as [e' [He' _]]. injection He' as Hc' _.
    apply Hco. exact Hc'.
Qed.

(** The point alone, with odds that lose nothing on average, under the
    rule that a shut point stays shut the way it shut: the open point
    stays open for sure. *)
Theorem alone_with_odds_and_the_rule_it_never_shuts :
  forall (M : latch_state -> latch_state -> nat) N,
  (forall j, M j open_both + M j closed_is + M j closed_isnt = N) ->
  (forall k, M open_both k + M closed_is k + M closed_isnt k = N) ->
  M closed_is closed_is = N -> M closed_isnt closed_isnt = N ->
  M open_both open_both = N /\ M closed_is open_both = 0 /\ M closed_isnt open_both = 0.
Proof.
  intros M N Hr Hc H1 H2.
  pose proof (Hr closed_is). pose proof (Hr closed_isnt). pose proof (Hc open_both). lia.
Qed.

(** ** Shut for sure, by any measure.  Odds are given as weights.  The
    step reshuffles the states (it has a way back, so it never forgets).
    If afterwards the point is shut for sure, the list of the outside's
    odds is the list of the whole's odds before, in another order (states
    with no chance left out).  So any measure of uncertainty that looks
    only at the odds gives the outside afterward exactly what it gave the
    whole before: the guessing chance, Shannon's measure, any other.  From
    a start where the outside does not know the road, the whole's odds are
    the point's odds times the outside's. *)
Lemma Permutation_filter_ : forall {A} (f : A -> bool) l l',
  Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  intros A f l l' H. induction H; simpl.
  - constructor.
  - destruct (f x); [constructor |]; exact IHPermutation.
  - destruct (f x), (f y); try constructor; try apply Permutation_refl.
  - eapply perm_trans; eassumption.
Qed.

Section ShutForSureOdds.

Variable E : Type.
Variable allE : list E.
Hypothesis allE_nodup : NoDup allE.
Hypothesis allE_complete : forall e, In e allE.
Variable G Ginv : latch_state * E -> latch_state * E.
Hypothesis back_forth : forall x, Ginv (G x) = x.
Hypothesis forth_back : forall y, G (Ginv y) = y.
Variable w : latch_state * E -> nat.
Variable c : latch_state.

Definition w_after (y : latch_state * E) : nat := w (Ginv y).
Hypothesis shut_for_sure : forall y, 0 < w_after y -> fst y = c.

Definition all_states : list (latch_state * E) :=
  list_prod [open_both; closed_is; closed_isnt] allE.
Definition outside_after (e : E) : nat :=
  w_after (open_both, e) + w_after (closed_is, e) + w_after (closed_isnt, e).
Definition pos (n : nat) : bool := 0 <? n.

Lemma all_states_nodup : NoDup all_states.
Proof.
  apply NoDup_prod; [| exact allE_nodup].
  repeat constructor; simpl; intuition discriminate.
Qed.

Lemma all_states_complete : forall x, In x all_states.
Proof. intros [s e]. apply in_prod; [destruct s; simpl; auto | apply allE_complete]. Qed.

Lemma zero_lane_on : forall s, s <> c -> forall l : list E,
  filter pos (map (fun e => w_after (s, e)) l) = [].
Proof.
  intros s Hs l. induction l as [| e l IH]; simpl; [reflexivity |].
  destruct (w_after (s, e)) eqn:Ew; simpl; [exact IH |].
  exfalso. apply Hs. apply (shut_for_sure (s, e)). rewrite Ew. lia.
Qed.

Lemma zero_lane : forall s, s <> c -> filter pos (map (fun e => w_after (s, e)) allE) = [].
Proof. intros s Hs. apply zero_lane_on. exact Hs. Qed.

Theorem shut_for_sure_the_outside_has_the_odds_of_the_whole :
  Permutation (filter pos (map outside_after allE)) (filter pos (map w all_states)).
Proof.
  assert (Hperm : Permutation (map Ginv all_states) all_states).
  { apply NoDup_Permutation.
    - apply NoDup_map_on; [exact all_states_nodup |].
      intros a b _ _ H. rewrite <- (forth_back a), <- (forth_back b), H. reflexivity.
    - exact all_states_nodup.
    - intro x. split; intros _; [apply all_states_complete |].
      apply in_map_iff. exists (G x). split; [apply back_forth | apply all_states_complete]. }
  apply Permutation_trans with (filter pos (map w_after all_states)).
  2: { apply Permutation_filter_. unfold w_after. rewrite <- (map_map Ginv w).
       apply Permutation_map. exact Hperm. }
  assert (Hlanes : map w_after all_states =
    map (fun e => w_after (open_both, e)) allE ++ map (fun e => w_after (closed_is, e)) allE ++
    map (fun e => w_after (closed_isnt, e)) allE).
  { unfold all_states. simpl. rewrite !app_nil_r, !map_app, !map_map. reflexivity. }
  assert (Hout : forall e, outside_after e = w_after (c, e)).
  { intro e. unfold outside_after.
    assert (Hz : forall s, s <> c -> w_after (s, e) = 0).
    { intros s Hs. destruct (w_after (s, e)) eqn:Ew; [reflexivity |].
      exfalso. apply Hs. apply (shut_for_sure (s, e)). rewrite Ew. lia. }
    destruct c;
      [rewrite (Hz closed_is), (Hz closed_isnt) by discriminate
      | rewrite (Hz open_both), (Hz closed_isnt) by discriminate
      | rewrite (Hz open_both), (Hz closed_is) by discriminate]; lia. }
  rewrite (map_ext _ _ Hout). rewrite Hlanes, !filter_app.
  assert (Hc : c = open_both \/ c = closed_is \/ c = closed_isnt) by (destruct c; auto).
  destruct Hc as [Hc | [Hc | Hc]].
  - rewrite (zero_lane closed_is), (zero_lane closed_isnt) by (rewrite Hc; discriminate).
    rewrite Hc, !app_nil_r. apply Permutation_refl.
  - rewrite (zero_lane open_both), (zero_lane closed_isnt) by (rewrite Hc; discriminate).
    rewrite Hc, app_nil_r. apply Permutation_refl.
  - rewrite (zero_lane open_both), (zero_lane closed_is) by (rewrite Hc; discriminate).
    rewrite Hc. apply Permutation_refl.
Qed.

End ShutForSureOdds.

(* ===================================================================== *)
(** * 3. Uncertainty as the chance of guessing right *)
(* ===================================================================== *)

(** Weights out of 8.  At the start the point is open or shut as the
    point, even odds, and the outside is 0 with odds 1/2 and 1 or 2 with
    odds 1/4 each, and the two do not know about each other (the weight of
    each pair is the product).  The step reshuffles four of the nine
    states and leaves the rest alone: it never forgets.  After it the
    point is shut as the point 5 times in 8 instead of 4, so the best
    guess about the point is right more often, and the outside's odds are
    exactly what they were, so by any measure the outside is no more
    uncertain.  The point is not shut for sure, and by Shannon's measure
    its uncertainty went up (1 bit to about 1.30): section 1 rules out
    shutting for sure, and ch00_free_breaker.py checks the Shannon side. *)
Inductive three : Type := t0 | t1 | t2.

Definition guess_step (x : latch_state * three) : latch_state * three :=
  match x with
  | (open_both, t0) => (closed_is, t1)
  | (open_both, t1) => (open_both, t0)
  | (closed_is, t1) => (closed_isnt, t0)
  | (closed_isnt, t0) => (open_both, t1)
  | _ => x
  end.

Definition guess_back (y : latch_state * three) : latch_state * three :=
  match y with
  | (closed_is, t1) => (open_both, t0)
  | (open_both, t0) => (open_both, t1)
  | (closed_isnt, t0) => (closed_is, t1)
  | (open_both, t1) => (closed_isnt, t0)
  | _ => y
  end.

Definition pw (s : latch_state) : nat :=
  match s with open_both => 4 | closed_is => 4 | closed_isnt => 0 end.
Definition qw (e : three) : nat := match e with t0 => 4 | t1 => 2 | t2 => 2 end.
Definition before (x : latch_state * three) : nat := pw (fst x) * qw (snd x) / 8.
Definition after (y : latch_state * three) : nat := before (guess_back y).

Definition all3 := [t0; t1; t2].
Definition point_odds (w : latch_state * three -> nat) (s : latch_state) : nat :=
  sumL (fun e => w (s, e)) all3.
Definition outside_odds (w : latch_state * three -> nat) (e : three) : nat :=
  sumL (fun s => w (s, e)) [open_both; closed_is; closed_isnt].

Theorem the_point_gets_likelier_shut_and_the_outside_is_untouched :
  (forall x, guess_back (guess_step x) = x) /\ (forall y, guess_step (guess_back y) = y) /\
  never_forgets guess_step /\
  (forall s e, 8 * before (s, e) = pw s * qw e) /\
  map (point_odds before) [open_both; closed_is; closed_isnt] = [4; 4; 0] /\
  map (outside_odds before) all3 = [4; 2; 2] /\
  map (point_odds after) [open_both; closed_is; closed_isnt] = [2; 5; 1] /\
  map (outside_odds after) all3 = [4; 2; 2].
Proof.
  assert (Hbs : forall x, guess_back (guess_step x) = x) by (intros [[] []]; reflexivity).
  split; [exact Hbs |]. split; [intros [[] []]; reflexivity |].
  split; [| split; [intros [] []; reflexivity | repeat split; reflexivity]].
  intros x y H. rewrite <- (Hbs x), <- (Hbs y), H. reflexivity.
Qed.

(** Both parts easier to guess at once.  Weights out of 10, outside of two
    states a and b.  At the start the point is open or shut as the point,
    even odds; the outside is a with odds 2/5 and b with odds 3/5; the two
    do not know about each other.  A reshuffle of three states.  After it
    the point is shut as the point 6 times in 10 (the best guess was right
    5 times in 10), and the outside is at a 7 times in 10 (the best guess
    was right 6 times in 10).  Both parts got easier to guess, and nothing
    was forgotten.  By Shannon's measure the two together went up (from
    about 1.97 bits to about 2.25), checked in ch00_free_breaker.py. *)
Inductive two : Type := ta | tb.

Definition both_step (x : latch_state * two) : latch_state * two :=
  match x with
  | (closed_isnt, ta) => (open_both, tb)
  | (open_both, tb) => (closed_is, ta)
  | (closed_is, ta) => (closed_isnt, ta)
  | _ => x
  end.

Definition both_back (y : latch_state * two) : latch_state * two :=
  match y with
  | (open_both, tb) => (closed_isnt, ta)
  | (closed_is, ta) => (open_both, tb)
  | (closed_isnt, ta) => (closed_is, ta)
  | _ => y
  end.

Definition pw2 (s : latch_state) : nat :=
  match s with open_both => 1 | closed_is => 1 | closed_isnt => 0 end.
Definition qw2 (e : two) : nat := match e with ta => 2 | tb => 3 end.
Definition before2 (x : latch_state * two) : nat := pw2 (fst x) * qw2 (snd x).
Definition after2 (y : latch_state * two) : nat := before2 (both_back y).

Definition point_odds2 (w : latch_state * two -> nat) (s : latch_state) : nat := w (s, ta) + w (s, tb).
Definition outside_odds2 (w : latch_state * two -> nat) (e : two) : nat :=
  w (open_both, e) + w (closed_is, e) + w (closed_isnt, e).

Theorem both_parts_get_easier_to_guess :
  (forall x, both_back (both_step x) = x) /\ (forall y, both_step (both_back y) = y) /\
  never_forgets both_step /\
  (forall s e, 10 * before2 (s, e) = (5 * pw2 s) * (2 * qw2 e)) /\
  map (point_odds2 before2) [open_both; closed_is; closed_isnt] = [5; 5; 0] /\
  map (outside_odds2 before2) [ta; tb] = [4; 6] /\
  map (point_odds2 after2) [open_both; closed_is; closed_isnt] = [2; 6; 2] /\
  map (outside_odds2 after2) [ta; tb] = [7; 3].
Proof.
  assert (Hbs : forall x, both_back (both_step x) = x) by (intros [[] []]; reflexivity).
  split; [exact Hbs |]. split; [intros [[] []]; reflexivity |].
  split; [| split; [intros [] []; reflexivity | repeat split; reflexivity]].
  intros x y H. rewrite <- (Hbs x), <- (Hbs y), H. reflexivity.
Qed.

(** The same with the collision measure (the chance that two independent
    looks agree, the sum of the squared odds).  Weights out of 15.  The
    point is open 1/3, shut as the point 2/3; the outside is 0, 1, 2 with
    odds 1/5, 1/5, 3/5; they do not know about each other.  A reshuffle of
    four states.  The point's sum of squared weights goes from 125 to 131
    and the outside's from 99 to 101 (out of 225): both parts more
    concentrated by this measure too. *)
Definition coll_step (x : latch_state * three) : latch_state * three :=
  match x with
  | (closed_isnt, t2) => (open_both, t0)
  | (open_both, t0) => (closed_isnt, t2)
  | (open_both, t2) => (closed_is, t1)
  | (closed_is, t1) => (open_both, t2)
  | _ => x
  end.

Definition pw3 (s : latch_state) : nat :=
  match s with open_both => 1 | closed_is => 2 | closed_isnt => 0 end.
Definition qw3 (e : three) : nat := match e with t0 => 1 | t1 => 1 | t2 => 3 end.
Definition before3 (x : latch_state * three) : nat := pw3 (fst x) * qw3 (snd x).
Definition after3 (y : latch_state * three) : nat := before3 (coll_step y).

Definition sq_sum (l : list nat) : nat := sumL (fun x => x * x) l.

Theorem both_parts_more_concentrated_by_collision :
  (forall x, coll_step (coll_step x) = x) /\ never_forgets coll_step /\
  (forall s e, 15 * before3 (s, e) = (5 * pw3 s) * (3 * qw3 e)) /\
  map (point_odds before3) [open_both; closed_is; closed_isnt] = [5; 10; 0] /\
  map (outside_odds before3) all3 = [3; 3; 9] /\
  map (point_odds after3) [open_both; closed_is; closed_isnt] = [3; 11; 1] /\
  map (outside_odds after3) all3 = [2; 4; 9] /\
  sq_sum [5; 10; 0] = 125 /\ sq_sum [3; 11; 1] = 131 /\
  sq_sum [3; 3; 9] = 99 /\ sq_sum [2; 4; 9] = 101.
Proof.
  assert (Hinv : forall x, coll_step (coll_step x) = x) by (intros [[] []]; reflexivity).
  split; [exact Hinv |].
  split; [| split; [intros [] []; reflexivity | repeat split; reflexivity]].
  intros x y H. rewrite <- (Hinv x), <- (Hinv y), H. reflexivity.
Qed.

(** * The uncertainty worlds above don't keep the rule

    Each of them sends a shut state back to open, so none obeys the book's
    rule that shut stays shut the way it shut. *)

Theorem guess_step_reopens :
  guess_step (closed_isnt, t0) = (open_both, t1).
Proof. reflexivity. Qed.

Theorem both_step_reopens :
  both_step (closed_isnt, ta) = (open_both, tb).
Proof. reflexivity. Qed.

Theorem coll_step_reopens :
  coll_step (closed_isnt, t2) = (open_both, t0).
Proof. reflexivity. Qed.

Theorem swap_at_0_reopens :
  swap_at_0 (closed_is, 0) = (open_both, 0).
Proof. reflexivity. Qed.

(** * Every result, checked *)
Print Assumptions NoDup_map_on.
Print Assumptions NoDup_app_disj.
Print Assumptions NoDup_prod.
Print Assumptions possibilities_multiply_to_at_least_the_whole.
Print Assumptions shut_for_sure_the_outside_tells_the_whole_past.
Print Assumptions from_a_start_the_outside_does_not_know_shut_multiplies_the_outside.
Print Assumptions a_history_never_forgets.
Print Assumptions when_the_outside_holds_the_road_shutting_is_free.
Print Assumptions a_correlated_start_shuts_with_no_new_outside.
Print Assumptions no_history_makes_the_link_for_free.
Print Assumptions sumL_app.
Print Assumptions sumL_perm.
Print Assumptions sumL_le.
Print Assumptions sumL_ext.
Print Assumptions sumL_const.
Print Assumptions sumL_plus.
Print Assumptions sumL_swap.
Print Assumptions sumL_zero_each.
Print Assumptions split_all.
Print Assumptions sum_over_part.
Print Assumptions nothing_lost_on_average_never_narrows_the_possibilities.
Print Assumptions a_room_that_keeps_its_weight_lets_nothing_in.
Print Assumptions odds_shut_for_sure_the_outside_holds_the_whole.
Print Assumptions odds_under_the_rule_never_shut_with_a_finite_outside.
Print Assumptions alone_with_odds_and_the_rule_it_never_shuts.
Print Assumptions Permutation_filter_.
Print Assumptions all_states_nodup.
Print Assumptions all_states_complete.
Print Assumptions zero_lane_on.
Print Assumptions zero_lane.
Print Assumptions shut_for_sure_the_outside_has_the_odds_of_the_whole.
Print Assumptions the_point_gets_likelier_shut_and_the_outside_is_untouched.
Print Assumptions both_parts_get_easier_to_guess.
Print Assumptions both_parts_more_concentrated_by_collision.
Print Assumptions guess_step_reopens.
Print Assumptions both_step_reopens.
Print Assumptions coll_step_reopens.
Print Assumptions swap_at_0_reopens.
