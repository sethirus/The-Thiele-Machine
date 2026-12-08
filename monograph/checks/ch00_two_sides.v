(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be, its two moves and going in
   (latch_state, closing, close) are restated word for word from
   ch00_the_point.v. *)
(** The way in.  The opening chapter's last turn, proved.

    A whole is a thing with a whole in it: what shows at the edge, and under
    it a level for every whole number.  Level 0 is the edge.  Two wholes are
    the same when they agree at every level, so every result below is
    stated level by level and no axiom is used.

    The first part is for any thing at all with any step, so it covers
    every machine that steps.  The second part is the point.

      in_and_out, out_and_in    A whole is exactly an edge with a whole in
                                it, read both ways.  Any whole can sit in
                                under any edge.
      at_the_edge_it_is_the_same_step
                                Let what a thing was go one level in each
                                time it steps.  At the edge it takes the
                                step it always took.
      nothing_is_lost           Counted with what is in it, that step never
                                lands two wholes on one, whatever the step
                                at the edge forgets.
      the_road_goes_in          After the step, what is in is the whole as
                                it was.
      the_before_is_what_is_in  So the step is undone by looking in.
      one_level_per_tick        Each tick sends what was there one level
                                further in.
      what_has_a_before         A whole has a before exactly when its edge
                                is the step of what is one level in.
      the_only_such_step        Any step on wholes that looks the same at
                                the edge and keeps the whole as it was in
                                it is this step.
      seen_in_one_way           Anything with an edge and an inside is seen
                                as a whole in exactly one way.
      a_point_alone_shuts       The point, alone, with the way in: it
                                shuts either way, at the edge it moves like
                                going in, and nothing is lost.
      shut_it_stays_shut        Shut, it stays shut the way it shut.
      an_open_edge_never_comes_back
                                Once it has gone in, the edge is never open
                                again.
      with_the_way_in_stopped_two_land_on_one
                                Stop the way in anywhere: give the thing
                                only finitely many ways to be inside,
                                however many.  If its step at the edge
                                lands two on one, the whole does too.
      the_point_with_the_way_in_stopped
                                The same for the point, either way of
                                shutting.
      plain_room_would_do       What is kept does not have to be the whole
                                again for nothing to be lost.  One number is
                                room enough, when it steps differently from
                                each way the point was.
      an_open_dot_has_no_before Going in never arrives at an open dot, so it
                                does not reach every whole.
      kept_dots_nothing_is_lost, one_more_dot_every_tick
                                The same on the page's own picture, where a
                                point holds one dot for each time it has
                                gone in: going in never lands two on one,
                                and the point holds one more dot after every
                                tick, so it is never where it was.
      sliding_reaches_every_way, sliding_loses_nothing,
      after_k_ticks_the_dot_is_what_sat_k_places_out
                                With the string run both ways, sliding it
                                one place loses nothing and reaches every
                                way, and the dot after k ticks is what sat
                                k places out. *)
Require Import Arith Lia List FinFun ZArith.
Import ListNotations.

(** * Any thing that steps *)
Section AnyMachine.
  Variable A : Type.            (* what shows at the edge *)
  Variable s : A -> A.          (* its step, whatever it is *)

  Definition whole := nat -> A.
  Definition edge (x : whole) : A := x 0.
  Definition inside (x : whole) : whole := fun n => x (S n).
  Definition put (a : A) (x : whole) : whole :=
    fun n => match n with 0 => a | S m => x m end.

  Theorem in_and_out : forall x n, put (edge x) (inside x) n = x n.
  Proof. intros x [|n]; reflexivity. Qed.

  Theorem out_and_in : forall a x,
    edge (put a x) = a /\ forall n, inside (put a x) n = x n.
  Proof. intros; split; reflexivity. Qed.

  (** The edge takes its step; what the whole was goes one level in. *)
  Definition go_in (x : whole) : whole := put (s (edge x)) x.

  Theorem at_the_edge_it_is_the_same_step : forall x,
    edge (go_in x) = s (edge x).
  Proof. reflexivity. Qed.

  Theorem nothing_is_lost : forall x y,
    (forall n, go_in x n = go_in y n) -> forall n, x n = y n.
  Proof. intros x y H n. exact (H (S n)). Qed.

  Theorem the_road_goes_in : forall x n, inside (go_in x) n = x n.
  Proof. reflexivity. Qed.

  Theorem the_before_is_what_is_in : forall x y,
    (forall n, go_in x n = y n) -> forall n, x n = inside y n.
  Proof. intros x y H n. unfold inside. rewrite <- H. reflexivity. Qed.

  Fixpoint ticks (k : nat) (x : whole) : whole :=
    match k with 0 => x | S j => go_in (ticks j x) end.

  Theorem one_level_per_tick : forall k x n, ticks k x (k + n) = x n.
  Proof. induction k; intros x n; simpl; [reflexivity | apply IHk]. Qed.

  Theorem what_has_a_before : forall y,
    edge y = s (edge (inside y)) <-> exists x, forall n, go_in x n = y n.
  Proof.
    intro y. split.
    - intro H. exists (inside y). intros [|n]; [symmetry; exact H | reflexivity].
    - intros [x H]. unfold inside, edge. rewrite <- (H 0), <- (H 1). reflexivity.
  Qed.

  Theorem the_only_such_step : forall t : whole -> whole,
    (forall x, edge (t x) = s (edge x)) ->
    (forall x n, inside (t x) n = x n) ->
    forall x n, t x n = go_in x n.
  Proof. intros t Ho Hi x [|n]; [exact (Ho x) | exact (Hi x n)]. Qed.

  (** Anything with an edge and an inside is seen as a whole one way. *)
  Section SeenInOneWay.
    Variable Y : Type.
    Variable o : Y -> A.        (* what a Y shows at its edge *)
    Variable i : Y -> Y.        (* what is in a Y: a Y *)
    Fixpoint deep (n : nat) (y : Y) : Y :=
      match n with 0 => y | S m => deep m (i y) end.
    Definition seen (y : Y) : whole := fun n => o (deep n y).

    Theorem seen_keeps_the_edge : forall y, edge (seen y) = o y.
    Proof. reflexivity. Qed.

    Theorem seen_keeps_the_inside : forall y n,
      inside (seen y) n = seen (i y) n.
    Proof. reflexivity. Qed.

    Theorem seen_in_one_way : forall h : Y -> whole,
      (forall y, edge (h y) = o y) ->
      (forall y n, inside (h y) n = h (i y) n) ->
      forall y n, h y n = seen y n.
    Proof.
      intros h Ho Hi y n. revert y. induction n; intro y.
      - exact (Ho y).
      - change (h y (S n)) with (inside (h y) n). rewrite Hi, IHn. reflexivity.
    Qed.
  End SeenInOneWay.
End AnyMachine.

Arguments edge {A}. Arguments inside {A}. Arguments put {A}.
Arguments go_in {A}. Arguments ticks {A}.

(** * The point *)
Inductive latch_state : Type := open_both | closed_is | closed_isnt.
Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

Definition point_goes_in (c : closing) : whole latch_state -> whole latch_state :=
  go_in (fun s => close s c).

Theorem a_point_alone_shuts : forall (c : closing) (x : whole latch_state),
  edge x = open_both ->
  edge (point_goes_in c x) = close open_both c /\
  edge (point_goes_in c x) <> open_both /\
  (forall y, (forall n, point_goes_in c x n = point_goes_in c y n) ->
             forall n, x n = y n).
Proof.
  intros c x H. unfold point_goes_in. repeat split.
  - rewrite at_the_edge_it_is_the_same_step, H. reflexivity.
  - rewrite at_the_edge_it_is_the_same_step, H. destruct c; discriminate.
  - intros y Hy. exact (nothing_is_lost _ _ x y Hy).
Qed.

Theorem shut_it_stays_shut : forall (c : closing) (x : whole latch_state),
  edge x <> open_both -> edge (point_goes_in c x) = edge x.
Proof.
  intros c x H. unfold point_goes_in. rewrite at_the_edge_it_is_the_same_step.
  destruct (edge x); [contradiction | reflexivity | reflexivity].
Qed.

Theorem an_open_edge_never_comes_back :
  forall (c : closing) (x : whole latch_state) k,
  edge x = open_both ->
  edge (ticks (fun s => close s c) (S k) x) <> open_both.
Proof.
  intros c x k H. induction k.
  - simpl. rewrite at_the_edge_it_is_the_same_step, H. destruct c; discriminate.
  - simpl in *. rewrite at_the_edge_it_is_the_same_step.
    destruct (edge (go_in (fun s => close s c) (ticks (fun s => close s c) k x)));
      [contradiction | discriminate | discriminate].
Qed.

(** * The way in, stopped *)
Lemma NoDup_app_apart : forall (T : Type) (l1 l2 : list T),
  NoDup l1 -> NoDup l2 -> (forall a, In a l1 -> ~ In a l2) -> NoDup (l1 ++ l2).
Proof.
  intros T l1 l2 H1 H2 Hd. induction l1 as [|a l1 IH]; simpl; [assumption|].
  inversion H1; subst. constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [contradiction|].
    exact (Hd a (or_introl eq_refl) Hin).
  - apply IH; [assumption|]. intros b Hb. apply Hd. right. assumption.
Qed.

Lemma two_land_on_one : forall (T U : Type)
  (decU : forall a b : U, {a = b} + {a <> b}) (g : T -> U) (l : list T),
  NoDup l -> ~ NoDup (map g l) ->
  exists x y, In x l /\ In y l /\ x <> y /\ g x = g y.
Proof.
  intros T U decU g l. induction l as [|a l IH]; intros Hn Hm.
  - exfalso. apply Hm. constructor.
  - inversion Hn; subst. destruct (in_dec decU (g a) (map g l)) as [Hin|Hout].
    + apply in_map_iff in Hin. destruct Hin as [b [Hb1 Hb2]].
      exists a, b. repeat split;
        [left; reflexivity | right; assumption | | symmetry; assumption].
      intro E. subst. contradiction.
    + destruct IH as [x [y [Hx [Hy [Hxy Hg]]]]]; [assumption| |].
      * intro Hnd. apply Hm. simpl. constructor; assumption.
      * exists x, y. repeat split; try (right; assumption); assumption.
Qed.

Section Stopped.
  Variable A : Type.                       (* any thing *)
  Variable s : A -> A.                     (* its step *)
  Variable B : Type.                       (* an inside with only so many ways *)
  Variable all : list B.
  Hypothesis all_B : forall b, In b all.
  Hypothesis B_not_empty : all <> [].
  Hypothesis decB : forall a b : B, {a = b} + {a <> b}.

  Theorem with_the_way_in_stopped_two_land_on_one :
    forall a1 a2 : A, a1 <> a2 -> s a1 = s a2 ->
    forall f : A * B -> A * B, (forall a b, fst (f (a, b)) = s a) ->
    exists x y, x <> y /\ f x = f y.
  Proof.
    intros a1 a2 Hne Hs f Hf.
    set (nb := nodup decB all).
    assert (Hnb : NoDup nb) by apply NoDup_nodup.
    assert (Hin : forall b, In b nb) by (intro b; apply nodup_In; apply all_B).
    assert (Hlen : length nb >= 1).
    { destruct nb as [|b0 l] eqn:E; [|simpl; lia].
      destruct all as [|b1 l1]; [contradiction|]. exact (match Hin b1 with end). }
    set (starts := map (pair a1) nb ++ map (pair a2) nb).
    assert (Hinj : forall a : A, Injective (pair a : B -> A * B)).
    { intros a b b' E. inversion E. reflexivity. }
    assert (Hst : NoDup starts).
    { apply NoDup_app_apart.
      - apply Injective_map_NoDup; [apply Hinj | assumption].
      - apply Injective_map_NoDup; [apply Hinj | assumption].
      - intros x Hx1 Hx2. apply in_map_iff in Hx1. apply in_map_iff in Hx2.
        destruct Hx1 as [b [E1 _]]. destruct Hx2 as [b' [E2 _]]. subst x.
        inversion E2. apply Hne. symmetry. assumption. }
    set (g := fun x : A * B => snd (f x)).
    assert (Hno : ~ NoDup (map g starts)).
    { intro Hnd. assert (Hle : length (map g starts) <= length nb).
      { apply NoDup_incl_length; [assumption|]. intros b _. apply Hin. }
      unfold starts in Hle. rewrite map_length, app_length, !map_length in Hle. lia. }
    destruct (two_land_on_one _ _ decB g starts Hst Hno) as [x [y [Hx [Hy [Hxy Hg]]]]].
    exists x, y. split; [assumption|].
    assert (Hfst : forall z, In z starts -> fst (f z) = s a1).
    { intros z Hz. apply in_app_or in Hz. destruct Hz as [Hz|Hz]; apply in_map_iff in Hz;
        destruct Hz as [b [E _]]; subst z; rewrite Hf; [reflexivity | symmetry; assumption]. }
    unfold g in Hg. specialize (Hfst x Hx) as Fx. specialize (Hfst y Hy) as Fy.
    destruct (f x) as [p q], (f y) as [p' q']. simpl in *. subst. reflexivity.
  Qed.
End Stopped.

Theorem the_point_with_the_way_in_stopped :
  forall (c : closing) (B : Type) (all : list B),
  (forall b, In b all) -> all <> [] -> (forall a b : B, {a = b} + {a <> b}) ->
  forall f : latch_state * B -> latch_state * B,
  (forall p q, fst (f (p, q)) = close p c) ->
  exists x y, x <> y /\ f x = f y.
Proof.
  intros c B all H1 H2 H3 f Hf.
  apply (with_the_way_in_stopped_two_land_on_one latch_state (fun p => close p c)
           B all H1 H2 H3 open_both (close open_both c));
    [destruct c; discriminate | destruct c; reflexivity | assumption].
Qed.

(** * Plain room would do *)
Definition code (p : latch_state) : nat :=
  match p with open_both => 0 | closed_is => 1 | closed_isnt => 2 end.

Definition count_step (c : closing) (x : latch_state * nat) : latch_state * nat :=
  (close (fst x) c, 3 * snd x + code (fst x)).

Theorem plain_room_would_do : forall c x y,
  count_step c x = count_step c y -> x = y.
Proof.
  intros c [p n] [q m] H. unfold count_step in H. simpl in H.
  inversion H as [[H1 H2]].
  assert (code p = code q /\ n = m) as [Hc Hn] by (destruct p, q; simpl in *; lia).
  subst. destruct p, q; simpl in Hc; try discriminate; reflexivity.
Qed.

(** * Going in does not reach every whole *)
Theorem an_open_dot_has_no_before : forall (c : closing) (x y : whole latch_state),
  (forall n, point_goes_in c x n = y n) -> edge y <> open_both.
Proof.
  intros c x y H. unfold edge. rewrite <- (H 0%nat). unfold point_goes_in.
  change (go_in (fun s => close s c) x 0%nat) with (close (x 0%nat) c).
  destruct (x 0%nat), c; discriminate.
Qed.

(** * The page's own picture: one dot kept for each time the point has gone in *)
Definition kept : Type := (latch_state * list latch_state)%type.

Definition closes_over (c : closing) (w : kept) : kept :=
  (close (fst w) c, fst w :: snd w).

Theorem kept_dots_nothing_is_lost : forall c w1 w2,
  closes_over c w1 = closes_over c w2 -> w1 = w2.
Proof.
  intros c [d1 k1] [d2 k2] H. unfold closes_over in H. simpl in H.
  inversion H. reflexivity.
Qed.

Theorem one_more_dot_every_tick : forall c w,
  length (snd (closes_over c w)) = S (length (snd w)) /\ closes_over c w <> w.
Proof.
  intros c [d k]. unfold closes_over. simpl. split; [reflexivity|].
  intro H. inversion H as [[H1 H2]].
  apply (f_equal (@length latch_state)) in H2. simpl in H2. lia.
Qed.

(** * The string run both ways *)
Definition two_way : Type := Z -> latch_state.
Definition slide (x : two_way) : two_way := fun n => x (n - 1)%Z.
Fixpoint slides (k : nat) (x : two_way) : two_way :=
  match k with O => x | S j => slide (slides j x) end.

Theorem sliding_reaches_every_way : forall y : two_way,
  exists x : two_way, forall n, slide x n = y n.
Proof.
  intro y. exists (fun n => y (n + 1)%Z). intro n. unfold slide.
  replace (n - 1 + 1)%Z with n by lia. reflexivity.
Qed.

Theorem sliding_loses_nothing : forall x y : two_way,
  (forall n, slide x n = slide y n) -> forall n, x n = y n.
Proof.
  intros x y H n. specialize (H (n + 1)%Z). unfold slide in H.
  replace (n + 1 - 1)%Z with n in H by lia. exact H.
Qed.

Theorem after_k_ticks_the_dot_is_what_sat_k_places_out : forall k (x : two_way),
  slides k x 0%Z = x (- Z.of_nat k)%Z.
Proof.
  assert (G : forall k (x : two_way) n, slides k x n = x (n - Z.of_nat k)%Z).
  { induction k; intros x n.
    - simpl. replace (n - 0)%Z with n by lia. reflexivity.
    - simpl slides. unfold slide. rewrite IHk. f_equal. lia. }
  intros k x. rewrite G. f_equal.
Qed.

(** * Every result, checked *)
Print Assumptions in_and_out.
Print Assumptions out_and_in.
Print Assumptions at_the_edge_it_is_the_same_step.
Print Assumptions nothing_is_lost.
Print Assumptions the_road_goes_in.
Print Assumptions the_before_is_what_is_in.
Print Assumptions one_level_per_tick.
Print Assumptions what_has_a_before.
Print Assumptions the_only_such_step.
Print Assumptions seen_in_one_way.
Print Assumptions a_point_alone_shuts.
Print Assumptions shut_it_stays_shut.
Print Assumptions an_open_edge_never_comes_back.
Print Assumptions NoDup_app_apart.
Print Assumptions two_land_on_one.
Print Assumptions with_the_way_in_stopped_two_land_on_one.
Print Assumptions the_point_with_the_way_in_stopped.
Print Assumptions plain_room_would_do.
Print Assumptions an_open_dot_has_no_before.
Print Assumptions kept_dots_nothing_is_lost.
Print Assumptions one_more_dot_every_tick.
Print Assumptions sliding_reaches_every_way.
Print Assumptions sliding_loses_nothing.
Print Assumptions after_k_ticks_the_dot_is_what_sat_k_places_out.

(** Decode a run from the open point without being given its age. *)
Module OpenOrigin.
Fixpoint walk (moves : list closing) (x : whole latch_state) :=
  match moves with [] => x | c::rest => walk rest (point_goes_in c x) end.

Lemma prefix_shut moves x :
  (forall j, j < length moves -> walk moves x j <> open_both) /\
  (forall n, walk moves x (length moves + n) = x n).
Proof.
  revert x. induction moves as [|c rest IH]; intro x.
  - simpl. split; [lia|reflexivity].
  - destruct (IH (point_goes_in c x)) as [Hprefix Htail]. split.
    + intros j Hj. simpl in Hj. destruct (Nat.lt_ge_cases j (length rest)) as [H|H].
      * apply Hprefix; assumption.
      * assert (E : j = length rest + 0) by lia. rewrite E. simpl walk.
        rewrite Htail. change (close (x 0) c <> open_both). destruct (x 0), c; discriminate.
    + intro n. simpl length. replace (S (length rest) + n) with (length rest + S n) by lia.
      simpl walk. rewrite Htail. reflexivity.
Qed.

Theorem open_origin_is_unique a b x y :
  edge x = open_both -> edge y = open_both ->
  (forall n, walk a x n = walk b y n) ->
  length a = length b /\ forall n, x n = y n.
Proof.
  intros X Y E. destruct (prefix_shut a x) as [PA TA].
  destruct (prefix_shut b y) as [PB TB].
  assert (OA : walk a x (length a) = open_both)
    by (replace (length a) with (length a + 0) by lia; rewrite TA; exact X).
  assert (OB : walk b y (length b) = open_both)
    by (replace (length b) with (length b + 0) by lia; rewrite TB; exact Y).
  assert (L : length a = length b).
  { destruct (Nat.lt_trichotomy (length a) (length b)) as [L|[L|L]]; auto.
    - exfalso. apply (PB _ L). rewrite <- E. exact OA.
    - exfalso. apply (PA _ L). rewrite E. exact OB. }
  split; [exact L|]. intro n. rewrite <- TA, <- TB, L. apply E.
Qed.
End OpenOrigin.
Print Assumptions OpenOrigin.prefix_shut.
Print Assumptions OpenOrigin.open_origin_is_unique.

From Coq Require Import ConstructiveEpsilon.
Definition open_at_dec (w : whole latch_state) n : {w n = open_both}+{w n <> open_both}.
Proof. destruct (w n); [left|right|right]; congruence. Defined.

Definition first_open w (terminates : exists n, w n = open_both) :=
  epsilon_smallest (fun n => w n = open_both) (open_at_dec w) terminates.

Lemma open_start_supplies_termination moves x :
  edge x = open_both -> exists n, OpenOrigin.walk moves x n = open_both.
Proof.
  intro H. exists (length moves + 0).
  rewrite (proj2 (OpenOrigin.prefix_shut moves x) 0). exact H.
Qed.

Theorem scan_recovers_origin moves x (open_start : edge x = open_both) :
  let w := OpenOrigin.walk moves x in
  let depth := proj1_sig (first_open w (open_start_supplies_termination moves x open_start)) in
  depth = length moves /\ forall n, w (depth + n) = x n.
Proof.
  cbv zeta. destruct (first_open _ _) as [d [Hopen Hleast]]. simpl.
  destruct (OpenOrigin.prefix_shut moves x) as [P T].
  assert (L : d <= length moves).
  { apply Hleast. replace (length moves) with (length moves + 0) by lia. rewrite T. exact open_start. }
  assert (E : d = length moves).
  { destruct (Nat.eq_dec d (length moves)); auto. exfalso. apply (P d ltac:(lia)); exact Hopen. }
  subst d. auto.
Qed.
Example shut_start_hides_its_age :
  forall n, OpenOrigin.walk [close_is] (fun _ => closed_is) n =
            OpenOrigin.walk [] (fun _ => closed_is) n.
Proof. intros []; reflexivity. Qed.
Print Assumptions scan_recovers_origin.
Print Assumptions shut_start_hides_its_age.
