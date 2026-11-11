(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The point's three ways to be, its two moves and going in
   (latch_state, closing, close) are restated word for word from
   ch00_the_point.v; the rule is restated for one move at a time. *)
(** Can a point shut for free?  The opening chapter's five answers, proved.

    Taken as given, and stated below as definitions: the point's three ways
    to be ([latch_state]); the rule that once shut, the edge stays shut the
    way it shut ([obeys]); settling, a move that takes open somewhere else
    ([settles]); never forgetting, no two states landing on one
    ([never_forgets]); and going in, one move for each way of shutting
    ([close]).  A whole is the point and an outside stepping together, a
    map on (point, outside) pairs.

      alone_and_able_to_lose_it_shuts_for_nothing
                                1. In a world that can lose things, the
                                point alone going in obeys the rule,
                                settles, and lands open and shut as the
                                point on one state.  Nothing else exists,
                                so nothing else changes.
      alone_and_losing_nothing_it_never_shuts
                                2. In a world that loses nothing, any move
                                of the point alone that obeys the rule and
                                never forgets leaves open open.
      the_forgotten_road_is_kept_outside
                                3. In a whole that never forgets, two
                                different point states that land on one
                                point state from the same outside leave the
                                outside different.  The road is kept
                                outside.
      a_finite_outside_runs_out 4. No whole that never forgets, beside a
                                finite outside (listed with no repeats, not
                                empty), moves the point like going in
                                whatever the outside is doing.
      with_endless_room_outside_it_shuts_and_loses_nothing
                                5. With a whole number outside, the keep
                                rule never forgets and moves the point like
                                going in: open goes to shut with 2n + 1
                                outside, the matching shut doubles n, and
                                the other shut stays as it is.
      NoDup_map_inj, NoDup_app_disjoint, NoDup_app_pair
                                the counting under 4.

    Every result is printed with its assumptions at the end. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Inductive latch_state : Type := open_both | closed_is | closed_isnt.

(** The rule worked out on the page: once shut, the edge stays shut the way
    it shut. *)
Definition obeys (step : latch_state -> latch_state) : Prop :=
  forall s, s <> open_both -> step s = s.

Definition settles (step : latch_state -> latch_state) : Prop :=
  step open_both <> open_both.

(** A step forgets when two different states land on one. *)
Definition never_forgets {X : Type} (f : X -> X) : Prop :=
  forall x y, f x = f y -> x = y.

Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

(** * 1. If things can be lost, shutting can be free. *)

(** Let the point be all there is.  Going in obeys the rule, settles the
    point, and forgets a road: open and shut land on one.  Nothing else
    exists to change, so nothing anywhere pays. *)
Theorem alone_and_able_to_lose_it_shuts_for_nothing :
  obeys (fun s => close s close_is) /\ settles (fun s => close s close_is) /\
  close open_both close_is = close closed_is close_is /\ open_both <> closed_is.
Proof. repeat split; try (intros [] H; try reflexivity; contradiction); discriminate. Qed.

(** * 2. If nothing is ever lost, a point alone never shuts. *)

Theorem alone_and_losing_nothing_it_never_shuts :
  forall step, obeys step -> never_forgets step -> step open_both = open_both.
Proof.
  intros step Hob Hnf.
  destruct (step open_both) eqn:E; [reflexivity | |].
  - assert (H : step closed_is = closed_is) by (apply Hob; congruence).
    assert (H2 : step closed_is = step open_both) by congruence.
    apply Hnf in H2. discriminate.
  - assert (H : step closed_isnt = closed_isnt) by (apply Hob; congruence).
    assert (H2 : step closed_isnt = step open_both) by congruence.
    apply Hnf in H2. discriminate.
Qed.

(** * 3. If nothing is ever lost, the road the point forgets is kept
    outside it. *)

(** A whole: the point and the rest, stepping together. *)
Section Whole.

Variable E : Type.
Variable G : latch_state * E -> latch_state * E.

Theorem the_forgotten_road_is_kept_outside : never_forgets G ->
  forall s t e, s <> t -> fst (G (s, e)) = fst (G (t, e)) ->
  snd (G (s, e)) <> snd (G (t, e)).
Proof.
  intros Hnf s t e Hst Hf Hs. apply Hst.
  assert (H : G (s, e) = G (t, e)).
  { destruct (G (s, e)) as [a b], (G (t, e)) as [c d]. simpl in *. subst. reflexivity. }
  apply Hnf in H. injection H. auto.
Qed.

(** The point moves like going in, whatever the rest is doing. *)
Definition moves_like_going_in (c : closing) : Prop :=
  forall s e, fst (G (s, e)) = close s c.

End Whole.

(** * 4. If nothing is ever lost and the outside is finite, the point
    never shuts. *)

Lemma NoDup_map_inj : forall {X Y : Type} (f : X -> Y) (l : list X),
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros X Y f l Hinj Hnd. induction Hnd as [| x l Hx Hnd IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hiny]].
  apply Hinj in Hy. subst. contradiction.
Qed.

Lemma NoDup_app_disjoint : forall {X : Type} (l1 l2 : list X),
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  intros X l1 l2 H1 H2 Hd. induction H1 as [| x l Hx Hnd IH]; simpl; [exact H2 |].
  constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [contradiction |].
    apply (Hd x); [left; reflexivity | exact Hin].
  - apply IH. intros y Hy1 Hy2. apply (Hd y); [right; exact Hy1 | exact Hy2].
Qed.

Lemma NoDup_app_pair : forall {E : Type} (a b : latch_state) (l : list E), a <> b ->
  NoDup l -> NoDup (map (pair a) l ++ map (pair b) l).
Proof.
  intros E a b l Hab Hnd. apply NoDup_app_disjoint.
  - apply NoDup_map_inj; [intros x y H; injection H; auto | exact Hnd].
  - apply NoDup_map_inj; [intros x y H; injection H; auto | exact Hnd].
  - intros x Hx Hy. apply in_map_iff in Hx, Hy.
    destruct Hx as [u [Hu _]], Hy as [v [Hv _]]. subst. injection Hv. auto.
Qed.

Theorem a_finite_outside_runs_out : forall (E : Type) (all : list E)
  (G : latch_state * E -> latch_state * E) (c : closing),
  NoDup all -> (forall e, In e all) -> all <> [] ->
  never_forgets G -> moves_like_going_in E G c -> False.
Proof.
  intros E all G c Hnd Hall Hne Hnf Hmv.
  set (shut := close open_both c).
  assert (Hshut : shut <> open_both) by (unfold shut; destruct c; discriminate).
  set (dom := map (pair open_both) all ++ map (pair shut) all).
  assert (Hdom : NoDup dom) by (apply NoDup_app_pair; [congruence | exact Hnd]).
  assert (Himg : NoDup (map G dom)) by (apply NoDup_map_inj; [exact Hnf | exact Hdom]).
  assert (Hincl : incl (map G dom) (map (pair shut) all)).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as [x [Hx Hin]]. subst y.
    destruct x as [s e]. apply in_map_iff.
    exists (snd (G (s, e))). split; [| apply Hall].
    assert (Hf : fst (G (s, e)) = shut).
    { rewrite (Hmv s e). unfold dom in Hin. apply in_app_or in Hin.
      destruct Hin as [Hin | Hin]; apply in_map_iff in Hin;
        destruct Hin as [e' [He' _]]; injection He' as <- <-; unfold shut.
      - reflexivity.
      - destruct c; reflexivity. }
    destruct (G (s, e)) as [a b]. simpl in *. subst. reflexivity. }
  apply NoDup_incl_length in Hincl; [| exact Himg].
  unfold dom in Hincl. rewrite map_length, app_length, !map_length in Hincl.
  destruct all; [contradiction | simpl in Hincl; lia].
Qed.

(** * 5. With an outside that never runs out, the point shuts and nothing
    is lost: each shutting writes its road outside. *)

Definition keep (c : closing) (x : latch_state * nat) : latch_state * nat :=
  let (s, n) := x in
  match s with
  | open_both => (close open_both c, 2 * n + 1)
  | _ => if match s, c with closed_is, close_is => true
                          | closed_isnt, close_isnt => true
                          | _, _ => false end
         then (s, 2 * n) else (s, n)
  end.

Theorem with_endless_room_outside_it_shuts_and_loses_nothing : forall c,
  never_forgets (keep c) /\ moves_like_going_in nat (keep c) c.
Proof.
  intro c. split.
  - intros [s n] [t m] H. destruct s, t, c; simpl in H; injection H; intros;
      first [discriminate | reflexivity | f_equal; lia | exfalso; lia].
  - intros [] e; destruct c; reflexivity.
Qed.

(** * Every result, checked *)
Print Assumptions alone_and_able_to_lose_it_shuts_for_nothing.
Print Assumptions alone_and_losing_nothing_it_never_shuts.
Print Assumptions the_forgotten_road_is_kept_outside.
Print Assumptions NoDup_map_inj.
Print Assumptions NoDup_app_disjoint.
Print Assumptions NoDup_app_pair.
Print Assumptions a_finite_outside_runs_out.
Print Assumptions with_endless_room_outside_it_shuts_and_loses_nothing.
