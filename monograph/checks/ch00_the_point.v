(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  The definitions it needs from the kernel (the order, the record,
   the toll, the member predicate ax_thiele, the merge theorem and the latch)
   are restated below word for word from coq/kernel/foundation/AxCore.v,
   AxMerge.v and AxThiele.v, so "Thiele machine" here is the kernel's. *)
(** The point: the claims of the book's opening chapter, proved.

    Taken as given, and stated below as definitions, each worked through
    with the reader on the page: chapter zero's definition of a Thiele machine
    (the kernel's member predicate, restated word for word); what a place is,
    its numbers, the same numbers making the same place ([place]); that a
    point has no parts, worked out on the page from its one place, so a
    point's state is its edge ([latch_state]); what settled means, that the
    edge stays shut the way it shut ([obeys]); and counting each way of
    shutting as its own move ([closing]).  Every claim the chapter marks as
    shown is proved below, or in the companion checks beside it:
    ch00_free_alone.v (the point alone, and the road kept outside),
    ch00_free_trilemma.v (a finite outside never lets it shut; a whole that
    never forgets, once settled, is somewhere new every tick),
    ch00_free_room.v (exactly one bit; an endless outside works),
    ch00_free_loopholes.v (a world that ends), and the breaker files.

      zero_dimensions_have_one_place, the_place_tells_nothing
                                with no numbers, every two places have the
                                same numbers; the place adds nothing to a
                                point's state.
      a_line_has_endless_room   with one number, every list misses one.
      three_ways_to_be          the point's ways to be, counted.
      settling_lands_two_arrows_on_one
                                under the rules, any move that settles the
                                point lands two states on one.
      however_it_moves_two_arrows_meet, the_charge_lands_on_a_merge
                                even without the third rule, any Thiele
                                machine on the three ways to be has a
                                settling move that merges, charged at least
                                one.
      going_in_obeys_the_rules, the_point_is_a_thiele_machine
                                going in, one way or the other, obeys the
                                rules and makes a Thiele machine.
      at_price_zero_it_is_not_a_thiele_machine,
      the_toll_inside_the_point_is_the_merge_price
                                priced at zero it isn't one; inside the point
                                the toll and a price on merges are the same
                                price.
      the_point_read_shut_or_not_is_the_latch
                                asked only whether it's shut, going in moves
                                like the kernel's latch.
      the_two_shut_ways_are_mirror_images,
      every_run_of_the_point_has_a_mirror_run
                                swapping the two labels everywhere turns every
                                arrow into an arrow.
      going_up_pays_in_room     a line read by whether it has moved yet is a
                                Thiele machine, no step of it sends two
                                places to one, and no finite list holds its
                                places.
      a_clock_asked_if_it_has_ticked_is_the_point
                                a clock asked only whether it has ticked yet
                                moves like the point's latch.
      a_point_has_no_room_for_two_parts,
      every_move_inside_a_point_lands_where_it_started,
      whatever_a_point_is_it_is_one_of_three
                                with one place, two parts can't be told apart
                                by where they are, every move lands where it
                                started, and told by its place and its edge a
                                point is one of three things.
      with_its_edge_open_a_point_reads_as_nothing,
      shut_it_can_be_told_from_nothing
                                open, a point is told the same as the nothing
                                (by computation, once described this way);
                                shut, it isn't.
      a_finite_part_leaves_the_endlessness_outside
                                a finite part of a whole no list holds leaves
                                the endlessness in what is around it.
      a_clock_that_ticks_the_same_on_both_roads_keeps_nothing,
      the_tally_does_not_keep_the_road
                                a clock or a tally that moves the same on
                                both roads keeps nothing about the road.
      one_way_to_be_is_not_a_thiele_machine
                                with nothing to tell apart, nothing settles.
      every_thiele_machine_asked_yes_or_no_has_the_latch_move
                                any Thiele machine, over any order, asked
                                whether it is at least as settled as some
                                mark, has a move that takes a no to a yes
                                and keeps every yes at yes. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.

(** * The kernel's definitions, restated word for word *)

(** * Orders given by a Boolean test *)

Record BPre (A : Type) : Type := {
  bp_leb : A -> A -> bool;
  bp_refl : forall x, bp_leb x x = true;
  bp_trans : forall x y z, bp_leb x y = true -> bp_leb y z = true ->
    bp_leb x z = true
}.

Definition bp_le {A} (P : BPre A) (x y : A) : Prop := bp_leb A P x y = true.

Lemma bp_le_refl : forall {A} (P : BPre A) x, bp_le P x x.
Proof. intros A [leb Hrefl Htrans] x. exact (Hrefl x). Qed.

Lemma bp_le_trans : forall {A} (P : BPre A) x y z,
  bp_le P x y -> bp_le P y z -> bp_le P x z.
Proof. intros A [leb Hrefl Htrans] x y z. exact (Htrans x y z). Qed.

(** Antisymmetry turns a preorder into a partial order.  It is a separate
    hypothesis because most of the toll does not use it. *)
Definition bp_antisym {A} (P : BPre A) : Prop :=
  forall x y, bp_le P x y -> bp_le P y x -> x = y.

(** The two-point order false < true. *)
Definition two_pre : BPre bool.
Proof.
  refine {| bp_leb := implb |}.
  - intros []; reflexivity.
  - intros [] [] []; simpl; auto.
Defined.

Lemma two_le : forall x y, bp_le two_pre x y <-> (x = true -> y = true).
Proof.
  intros [] []; unfold bp_le; simpl; split; intro H; auto; try discriminate;
    try (apply H; reflexivity).
Qed.

Lemma two_antisym : bp_antisym two_pre.
Proof.
  intros x y H1 H2. unfold bp_le in *.
  destruct x, y; simpl in *; try reflexivity; discriminate.
Qed.

(** The natural numbers as an infinite chain. *)
Definition nat_pre : BPre nat.
Proof.
  refine {| bp_leb := Nat.leb |}.
  - intro x. apply Nat.leb_refl.
  - intros x y z. rewrite !Nat.leb_le. apply Nat.le_trans.
Defined.

Lemma nat_pre_le : forall x y, bp_le nat_pre x y <-> x <= y.
Proof. intros x y. unfold bp_le. simpl. apply Nat.leb_le. Qed.

(** The discrete order on a type with Boolean equality: every point is
    comparable only with itself. *)
Definition disc_pre {A} (eqb : A -> A -> bool)
    (eqb_refl : forall x, eqb x x = true)
    (eqb_trans : forall x y z, eqb x y = true -> eqb y z = true -> eqb x z = true)
    : BPre A :=
  {| bp_leb := eqb; bp_refl := eqb_refl; bp_trans := eqb_trans |}.

(** * Axis systems *)

(** The fields of a certification system without its toll field (the toll
    is [ax_a2] below), with the one-bit reading replaced by a position in
    the order P.  The member predicate over these is [ax_thiele] in
    AxThiele.v. *)
Record AxSys (A : Type) (P : BPre A) : Type := mk_axsys {
  ax_state : Type;
  ax_instr : Type;
  ax_step : ax_state -> ax_instr -> ax_state;
  ax_cost : ax_instr -> nat;
  ax_rec : ax_state -> A
}.

Section Axis.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

Fixpoint ax_run (tr : list (ax_instr A P X)) (s : ax_state A P X) : ax_state A P X :=
  match tr with
  | [] => s
  | i :: rest => ax_run rest (ax_step A P X s i)
  end.

Fixpoint ax_total (tr : list (ax_instr A P X)) : nat :=
  match tr with
  | [] => 0
  | i :: rest => ax_cost A P X i + ax_total rest
  end.

(** A step leaves the down-set of the current record. *)
Definition ax_exits (s : ax_state A P X) (i : ax_instr A P X) : Prop :=
  ~ bp_le P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s).

(** The toll: a step that leaves the down-set costs at least 1. *)
Definition ax_a2 : Prop :=
  forall s i, ax_exits s i -> ax_cost A P X i >= 1.

(** The floor: any run that ends outside the down-set of where it started
    costs at least 1. *)
Definition ax_floor : Prop :=
  forall tr s, ~ bp_le P (ax_rec A P X (ax_run tr s)) (ax_rec A P X s) ->
    ax_total tr >= 1.

Lemma ax_run_app : forall l1 l2 s, ax_run (l1 ++ l2) s = ax_run l2 (ax_run l1 s).
Proof. induction l1; intros; simpl; auto. Qed.

Lemma ax_total_app : forall l1 l2, ax_total (l1 ++ l2) = ax_total l1 + ax_total l2.
Proof. induction l1; intros; simpl; [auto | rewrite IHl1; lia]. Qed.

(** The floor is exactly the toll, over any preorder. *)
Theorem ax_floor_iff_a2 : ax_floor <-> ax_a2.
Proof.
  split.
  - intros Hf s i Hex. specialize (Hf [i] s). simpl in Hf.
    assert (H : ax_total [i] >= 1) by (apply Hf; exact Hex).
    simpl in H. lia.
  - intros Ha tr. induction tr as [| i rest IH]; intros s Hnot.
    + simpl in Hnot. exfalso. apply Hnot. apply bp_le_refl.
    + simpl in *. destruct (bp_leb A P (ax_rec A P X (ax_step A P X s i))
                              (ax_rec A P X s)) eqn:Hle.
      * assert (Hn : ~ bp_le P (ax_rec A P X (ax_run rest (ax_step A P X s i)))
                                (ax_rec A P X (ax_step A P X s i))).
        { intro H. apply Hnot. eapply bp_le_trans; [exact H | exact Hle]. }
        specialize (IH _ Hn). lia.
      * assert (Hex : ax_exits s i) by (unfold ax_exits, bp_le; rewrite Hle; discriminate).
        specialize (Ha s i Hex). lia.
Qed.

(** The number of steps along a run that leave the down-set. *)
Fixpoint ax_exit_count (tr : list (ax_instr A P X)) (s : ax_state A P X) : nat :=
  match tr with
  | [] => 0
  | i :: rest =>
      (if bp_leb A P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s)
       then 0 else 1) + ax_exit_count rest (ax_step A P X s i)
  end.

(** The cost of a run is at least the number of its exits. *)
Theorem ax_cost_ge_exits : ax_a2 -> forall tr s, ax_total tr >= ax_exit_count tr s.
Proof.
  intros Ha tr. induction tr as [| i rest IH]; intro s; simpl; [lia |].
  specialize (IH (ax_step A P X s i)).
  destruct (bp_leb A P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s)) eqn:Hle.
  - lia.
  - assert (Hex : ax_exits s i) by (unfold ax_exits, bp_le; rewrite Hle; discriminate).
    specialize (Ha s i Hex). lia.
Qed.

(** On a growing record, leaving the down-set is a strict rise. *)
Definition ax_grows : Prop :=
  forall s i, bp_le P (ax_rec A P X s) (ax_rec A P X (ax_step A P X s i)).

Definition ax_rises (s : ax_state A P X) (i : ax_instr A P X) : Prop :=
  bp_le P (ax_rec A P X s) (ax_rec A P X (ax_step A P X s i)) /\
  ~ bp_le P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s).

Theorem ax_exit_is_strict_rise : ax_grows ->
  forall s i, ax_exits s i <-> ax_rises s i.
Proof.
  intros Hg s i. unfold ax_rises. split.
  - intro H. split; [apply Hg | exact H].
  - intros [_ H]. exact H.
Qed.

End Axis.

Arguments ax_run {A P X}.
Arguments ax_total {A P X}.
Arguments ax_exits {A P X}.
Arguments ax_a2 {A P X}.
Arguments ax_floor {A P X}.
Arguments ax_exit_count {A P X}.
Arguments ax_grows {A P X}.
Arguments ax_rises {A P X}.
Arguments ax_floor_iff_a2 {A P} X.
Arguments ax_cost_ge_exits {A P X} _ _ _.
Arguments ax_exit_is_strict_rise {A P X} _ _ _.


Lemma ax_NoDup_map_inj : forall {X Y : Type} (f : X -> Y) (l : list X),
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros X Y f l. induction l as [| x l IH]; intros Hinj Hnd; simpl; [constructor |].
  inversion Hnd as [| ? ? Hnotin Hl]; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [y [Hy Hyl]].
    assert (x = y) by (apply Hinj; [left; reflexivity | right; exact Hyl | symmetry; exact Hy]).
    subst y. exact (Hnotin Hyl).
  - apply IH; [| exact Hl]. intros a b Ha Hb. apply Hinj; right; assumption.
Qed.

Section Merge.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.

Local Notation S := (ax_state A P X).
Local Notation I := (ax_instr A P X).
Local Notation step := (ax_step A P X).
Local Notation rc := (ax_rec A P X).
Local Notation cost := (ax_cost A P X).

Definition ax_finite (all : list S) : Prop := NoDup all /\ forall s, In s all.

Definition ax_step_injective (i : I) : Prop :=
  forall a b, step a i = step b i -> a = b.

(** The states at or above the point a. *)
Definition ax_up (all : list S) (a : A) : list S :=
  filter (fun t => bp_leb A P a (rc t)) all.

Lemma ax_up_spec : forall all a, ax_finite all ->
  forall t, In t (ax_up all a) <-> bp_le P a (rc t).
Proof.
  intros all a [_ Hall] t. unfold ax_up. rewrite filter_In. split.
  - intros [_ H]. exact H.
  - intro H. split; [apply Hall | exact H].
Qed.

Lemma ax_up_nodup : forall all a, ax_finite all -> NoDup (ax_up all a).
Proof. intros all a [Hnd _]. apply NoDup_filter. exact Hnd. Qed.

(** A move that leaves the down-set of the record merges two states, or
    takes some state out of the up-set of the threshold it crossed. *)
Theorem ax_exit_merges_or_revokes :
  forall all s i, ax_finite all -> ax_exits (X := X) s i ->
    ~ ax_step_injective i \/
    exists t, bp_le P (rc (step s i)) (rc t) /\
              ~ bp_le P (rc (step s i)) (rc (step t i)).
Proof.
  intros all s i Hfin Hex.
  set (a := rc (step s i)).
  set (T := ax_up all a).
  destruct (existsb (fun t => negb (bp_leb A P a (rc (step t i)))) T) eqn:E.
  - right. apply existsb_exists in E as [t [Ht Hneg]]. exists t. split.
    + apply (ax_up_spec all a Hfin). exact Ht.
    + intro H. unfold bp_le in H. rewrite H in Hneg. discriminate.
  - left. intro Hinj.
    assert (Hnorev : forall t, In t T -> bp_le P a (rc (step t i))).
    { intros t Ht. unfold bp_le.
      destruct (bp_leb A P a (rc (step t i))) eqn:Hb; [reflexivity |]. exfalso.
      assert (Hex' : existsb (fun t => negb (bp_leb A P a (rc (step t i)))) T = true).
      { apply existsb_exists. exists t. split; [exact Ht | rewrite Hb; reflexivity]. }
      congruence. }
    assert (Hs : ~ In s T).
    { intro H. apply (ax_up_spec all a Hfin) in H. exact (Hex H). }
    assert (HndL : NoDup (s :: T)).
    { constructor; [exact Hs | apply ax_up_nodup; exact Hfin]. }
    assert (Hndm : NoDup (map (fun t => step t i) (s :: T))).
    { apply ax_NoDup_map_inj; [| exact HndL].
      intros x y _ _ H. exact (Hinj x y H). }
    assert (Hincl : incl (map (fun t => step t i) (s :: T)) T).
    { intros y Hy. apply in_map_iff in Hy as [x [<- Hx]]. destruct Hx as [<- | Hx].
      - apply (ax_up_spec all a Hfin). apply bp_le_refl.
      - apply (ax_up_spec all a Hfin). apply Hnorev. exact Hx. }
    pose proof (NoDup_incl_length Hndm Hincl) as Hlen.
    rewrite map_length in Hlen. simpl in Hlen. lia.
Qed.

(** With growth there is nothing to revoke, so the move merges. *)
Theorem ax_growth_exit_merges :
  forall all s i, ax_finite all -> ax_grows (X := X) -> ax_exits (X := X) s i ->
    ~ ax_step_injective i.
Proof.
  intros all s i Hfin Hg Hex.
  destruct (ax_exit_merges_or_revokes all s i Hfin Hex) as [H | [t [Ht Hnot]]];
    [exact H |].
  exfalso. apply Hnot. eapply bp_le_trans; [exact Ht | apply Hg].
Qed.

(** Landauer on the logic: a move that merges two states costs at least 1. *)
Definition ax_merging_priced : Prop :=
  forall i, ~ ax_step_injective i -> cost i >= 1.

(** The axis toll is a consequence of finiteness, growth and merge pricing. *)
Theorem ax_a2_from_merge_price :
  forall all, ax_finite all -> ax_grows (X := X) -> ax_merging_priced ->
    ax_a2 (X := X).
Proof.
  intros all Hfin Hg Hp s i Hex. apply Hp. eapply ax_growth_exit_merges; eauto.
Qed.

(** Merge pricing asks for more than the toll needs: the toll is exactly
    that every move which leaves the down-set somewhere, and merges, is
    priced. *)
End Merge.

Arguments ax_finite {A P} X.
Arguments ax_step_injective {A P} X _.
Arguments ax_merging_priced {A P} X.
Arguments ax_up {A P} X.
Arguments ax_exit_merges_or_revokes {A P X} _ _ _ _ _.
Arguments ax_growth_exit_merges {A P X} _ _ _ _ _ _.
Arguments ax_a2_from_merge_price {A P X} _ _ _ _.

(** * The member *)

Section Member.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable starts : ax_state A P X -> Prop.

(** A reading no move carries out of its down-set. *)
Definition ax_flat : Prop :=
  forall s i, bp_le P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s).

(** From some designated start, some run carries the reading out of its
    down-set. *)
Definition ax_distinction : Prop :=
  exists s tr, starts s /\
    ~ bp_le P (ax_rec A P X (ax_run tr s)) (ax_rec A P X s).

(** The toll, permanence, and a distinction some run makes. *)
Definition ax_thiele : Prop :=
  ax_a2 (X := X) /\ ax_grows (X := X) /\ ax_distinction.

(** The toll asks nothing of a flat reading. *)
Theorem flat_obeys_toll : ax_flat -> ax_a2 (X := X).
Proof. intros Hf s i Hex. exfalso. exact (Hex (Hf s i)). Qed.

Lemma ax_flat_run : ax_flat ->
  forall tr s, bp_le P (ax_rec A P X (ax_run tr s)) (ax_rec A P X s).
Proof.
  intros Hf tr. induction tr as [| i rest IH]; intro s; simpl.
  - apply bp_le_refl.
  - eapply bp_le_trans; [apply IH | apply Hf].
Qed.

(** No run of a flat reading leaves the down-set of its start. *)
Theorem flat_has_no_distinction : ax_flat -> ~ ax_distinction.
Proof. intros Hf [s [tr [_ Hnot]]]. exact (Hnot (ax_flat_run Hf tr s)). Qed.

(** Flat readings are outside the class, whatever the starts. *)
Theorem flat_is_not_thiele : ax_flat -> ~ ax_thiele.
Proof. intros Hf [_ [_ Hd]]. exact (flat_has_no_distinction Hf Hd). Qed.

Lemma ax_total_pos_has_priced : forall tr,
  ax_total (X := X) tr >= 1 -> exists i, In i tr /\ ax_cost A P X i >= 1.
Proof.
  induction tr as [| i rest IH]; simpl; intro H; [lia |].
  destruct (Nat.eq_dec (ax_cost A P X i) 0) as [Hz | Hnz].
  - rewrite Hz in H. simpl in H.
    destruct (IH H) as [j [Hj Hc]]. exists j. split; [right; exact Hj | exact Hc].
  - exists i. split; [left; reflexivity | lia].
Qed.

(** Every member has a move that costs. *)
Theorem thiele_has_a_priced_move : ax_thiele -> exists i, ax_cost A P X i >= 1.
Proof.
  intros [Ha [_ [s [tr [_ Hnot]]]]].
  destruct (ax_total_pos_has_priced tr (proj2 (ax_floor_iff_a2 X) Ha tr s Hnot))
    as [i [_ Hi]].
  exists i. exact Hi.
Qed.

(** Every member has the floor: a run that leaves the down-set of its
    start costs at least 1. *)
Theorem thiele_floor : ax_thiele -> ax_floor (X := X).
Proof. intros [Ha _]. exact (proj2 (ax_floor_iff_a2 X) Ha). Qed.

End Member.

Arguments ax_flat {A P} X.
Arguments ax_distinction {A P} X starts.
Arguments ax_thiele {A P} X starts.

(** * Members over the two-point order *)

Section TwoPoint.

Variable X : AxSys bool two_pre.
Variable starts : ax_state bool two_pre X -> Prop.

Lemma two_not_le : forall a b, ~ bp_le two_pre a b -> a = true /\ b = false.
Proof.
  intros [] [] H; try (split; reflexivity); exfalso; apply H; unfold bp_le; reflexivity.
Qed.

Lemma two_point_run_crosses : forall tr s,
  ax_rec bool two_pre X s = false ->
  ax_rec bool two_pre X (ax_run tr s) = true ->
  exists i t, In i tr /\ ax_rec bool two_pre X t = false /\
    ax_rec bool two_pre X (ax_step bool two_pre X t i) = true.
Proof.
  induction tr as [| i rest IH]; intros s H0 H1; simpl in H1.
  - rewrite H0 in H1. discriminate.
  - destruct (ax_rec bool two_pre X (ax_step bool two_pre X s i)) eqn:E.
    + exists i, s. split; [left; reflexivity | split; [exact H0 | exact E]].
    + destruct (IH _ E H1) as [j [t [Hj Ht]]].
      exists j, t. split; [right; exact Hj | exact Ht].
Qed.

(** Over the two-point order a member has a move that raises the reading
    from some no-state, and that move, like every move, keeps every
    yes-state at yes. *)
Theorem two_point_member_raising_move : ax_thiele X starts ->
  exists i,
    (exists s, ax_rec bool two_pre X s = false /\
               ax_rec bool two_pre X (ax_step bool two_pre X s i) = true) /\
    (forall s, ax_rec bool two_pre X s = true ->
               ax_rec bool two_pre X (ax_step bool two_pre X s i) = true).
Proof.
  intros [_ [Hg [s [tr [_ Hnot]]]]].
  destruct (two_not_le _ _ Hnot) as [H1 H0].
  destruct (two_point_run_crosses tr s H0 H1) as [i [t [_ Hit]]].
  exists i. split; [exists t; exact Hit |].
  intros u Hu. exact (proj1 (two_le _ _) (Hg u i) Hu).
Qed.

End TwoPoint.

(** * The smallest machine *)

(** Two states, no and yes; one move that sends both to yes at price 1;
    the reading is the state.  This is [stamp_sys] of AxMerge with its
    move priced. *)
Definition latch_sys : AxSys bool two_pre :=
  mk_axsys bool two_pre bool unit (fun _ _ => true) (fun _ => 1) (fun b => b).

(** The latch is a member, started at no. *)
Theorem latch_is_thiele : ax_thiele latch_sys (fun b => b = false).
Proof.
  unfold ax_thiele. repeat split.
  - intros s i _. simpl. lia.
  - intros s i. destruct s; unfold bp_le; simpl; reflexivity.
  - exists false, [tt]. split; [reflexivity |]. unfold bp_le. simpl. discriminate.
Qed.


(** * The point *)

(** ** Places *)

(** A place in n dimensions is said by n numbers. *)
Definition place (n : nat) : Type := { v : list nat | length v = n }.

Definition here : place 0 := exist _ [] eq_refl.

Theorem zero_dimensions_have_one_place : forall p q : place 0, proj1_sig p = proj1_sig q.
Proof.
  intros [v Hv] [w Hw]. simpl.
  destruct v; [| discriminate]. destruct w; [reflexivity | discriminate].
Qed.

(** ** The point's ways to be *)

(** Open, or shut one of two ways. *)
Inductive latch_state : Type := open_both | closed_is | closed_isnt.

Theorem the_place_tells_nothing : forall (p q : place 0) (a b : latch_state),
  (proj1_sig p, a) = (proj1_sig q, b) <-> a = b.
Proof.
  intros p q a b. rewrite (zero_dimensions_have_one_place p q). split.
  - intro H. injection H. auto.
  - intros ->. reflexivity.
Qed.

Lemma max_bounds : forall l y, In y l -> y <= fold_right Nat.max 0 l.
Proof.
  induction l as [| z l IH]; simpl; [contradiction |].
  intros y [-> | Hy]; [lia | specialize (IH y Hy); lia].
Qed.

Theorem a_line_has_endless_room : forall l : list nat, exists x, ~ In x l.
Proof.
  intro l. exists (S (fold_right Nat.max 0 l)). intro H.
  pose proof (max_bounds l _ H). lia.
Qed.

Definition is_closed (s : latch_state) : bool := match s with open_both => false | _ => true end.

Lemma latch_states_all : forall s : latch_state, In s [open_both; closed_is; closed_isnt].
Proof. intros [| |]; simpl; [left | right; left | right; right; left]; reflexivity. Qed.

Lemma latch_states_nodup : NoDup [open_both; closed_is; closed_isnt].
Proof.
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate |].
  constructor; [simpl; intuition discriminate | constructor].
Qed.

Theorem three_ways_to_be : forall (I : Type) (step : latch_state -> I -> latch_state) (price : I -> nat),
  ax_finite (mk_axsys bool two_pre latch_state I step price is_closed)
            [open_both; closed_is; closed_isnt].
Proof. intros I step price. split; [exact latch_states_nodup | exact latch_states_all]. Qed.

(** ** The third rule *)

(** A move obeys the rules when a shut latch stays shut the way it shut. *)
Definition obeys {I : Type} (step : latch_state -> I -> latch_state) : Prop :=
  forall s c, s <> open_both -> step s c = s.

Theorem settling_lands_two_arrows_on_one : forall (I : Type) (step : latch_state -> I -> latch_state) c,
  obeys step -> step open_both c <> open_both ->
  step (step open_both c) c = step open_both c /\
  exists a b, a <> b /\ step a c = step b c.
Proof.
  intros I step c Hob Hs. split.
  - apply Hob. exact Hs.
  - exists open_both, (step open_both c). split.
    + intro E. apply Hs. symmetry. exact E.
    + symmetry. apply Hob. exact Hs.
Qed.

(** ** However it moves *)

Section AnyPoint.

Variables (I : Type) (step : latch_state -> I -> latch_state) (price : I -> nat).
Variable starts : latch_state -> Prop.

Let X := mk_axsys bool two_pre latch_state I step price is_closed.

Theorem however_it_moves_two_arrows_meet : ax_thiele X starts ->
  exists s i, ax_exits (X := X) s i /\ ~ ax_step_injective X i.
Proof.
  intros HT. destruct (two_point_member_raising_move X starts HT) as [i [[s [Hs Hsi]] _]].
  assert (Hex : ax_exits (X := X) s i).
  { unfold ax_exits, bp_le. rewrite Hs, Hsi. simpl. discriminate. }
  exists s, i. split; [exact Hex |].
  exact (ax_growth_exit_merges (X := X) [open_both; closed_is; closed_isnt] s i
           (three_ways_to_be I step price) (proj1 (proj2 HT)) Hex).
Qed.

Theorem the_charge_lands_on_a_merge : ax_thiele X starts ->
  exists i, ax_cost bool two_pre X i >= 1 /\ ~ ax_step_injective X i.
Proof.
  intros HT. destruct (however_it_moves_two_arrows_meet HT) as [s [i [Hex Hm]]].
  exists i. split; [exact (proj1 HT s i Hex) | exact Hm].
Qed.

End AnyPoint.

(** ** Going in *)

Inductive closing : Type := close_is | close_isnt.

(** Going in shuts an open latch one way or the other; a shut latch stays as
    it is. *)
Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

Theorem going_in_obeys_the_rules : obeys close /\ close open_both close_is = closed_is /\
  close open_both close_isnt = closed_isnt.
Proof. split; [intros [| |] c H; [contradiction H; reflexivity | reflexivity | reflexivity] | split; reflexivity]. Qed.

Definition the_point_machine (price : closing -> nat) : AxSys bool two_pre :=
  mk_axsys bool two_pre latch_state closing close price is_closed.

Definition point_one : AxSys bool two_pre := the_point_machine (fun _ => 1).

Lemma point_grows : forall price, ax_grows (X := the_point_machine price).
Proof. intros price [| |] [|]; unfold bp_le; simpl; reflexivity. Qed.

Theorem the_point_is_a_thiele_machine : ax_thiele point_one (fun s => s = open_both).
Proof.
  split; [| split].
  - intros s i _. simpl. lia.
  - apply point_grows.
  - exists open_both, [close_is]. split; [reflexivity |]. unfold bp_le. simpl. discriminate.
Qed.

(** ** The price *)

Theorem at_price_zero_it_is_not_a_thiele_machine : forall starts,
  ~ ax_thiele (the_point_machine (fun _ => 0)) starts.
Proof.
  intros starts [Ha _]. specialize (Ha open_both close_is).
  assert (H : ax_exits (X := the_point_machine (fun _ => 0)) open_both close_is).
  { unfold ax_exits, bp_le. simpl. discriminate. }
  specialize (Ha H). simpl in Ha. lia.
Qed.

Theorem the_toll_inside_the_point_is_the_merge_price : forall price,
  ax_a2 (X := the_point_machine price) <-> ax_merging_priced (the_point_machine price).
Proof.
  intro price. split.
  - intros Ha c _. apply (Ha open_both c). unfold ax_exits, bp_le.
    destruct c; simpl; discriminate.
  - intro Hm.
    apply (ax_a2_from_merge_price (X := the_point_machine price)
             [open_both; closed_is; closed_isnt]);
      [exact (three_ways_to_be closing close price) | apply point_grows | exact Hm].
Qed.

(** ** The smallest machine *)

Theorem the_point_read_shut_or_not_is_the_latch : forall s c,
  is_closed (close s c) = ax_step bool two_pre latch_sys (is_closed s) tt.
Proof. intros [| |] [|]; reflexivity. Qed.

(** ** Which way it shut *)

Definition mirror_state (s : latch_state) : latch_state :=
  match s with open_both => open_both | closed_is => closed_isnt | closed_isnt => closed_is end.

Definition mirror_closing (c : closing) : closing :=
  match c with close_is => close_isnt | close_isnt => close_is end.

Theorem the_two_shut_ways_are_mirror_images : forall s c,
  close (mirror_state s) (mirror_closing c) = mirror_state (close s c) /\
  is_closed (mirror_state s) = is_closed s /\
  mirror_state (mirror_state s) = s /\
  mirror_state closed_is = closed_isnt.
Proof. intros [| |] [|]; repeat split; reflexivity. Qed.

Theorem every_run_of_the_point_has_a_mirror_run : forall tr s,
  mirror_state (ax_run (X := point_one) tr s) =
  ax_run (X := point_one) (map mirror_closing tr) (mirror_state s).
Proof.
  induction tr as [| c tr IH]; intro s; [reflexivity |].
  simpl. rewrite IH. f_equal. destruct s, c; reflexivity.
Qed.

(** ** Going up *)

(** A line running on forever, or a clock: a number and a step that adds one,
    read by whether it has moved off its start yet. *)
Definition up_line : AxSys bool two_pre :=
  mk_axsys bool two_pre nat unit (fun n _ => S n) (fun _ => 1) (fun n => negb (Nat.eqb n 0)).

Theorem going_up_pays_in_room :
  ax_thiele up_line (fun n => n = 0) /\
  (forall i, ax_step_injective up_line i) /\
  (forall all, ~ ax_finite up_line all).
Proof.
  assert (Hg : ax_grows (X := up_line)).
  { intros n i. unfold bp_le. simpl. destruct n; reflexivity. }
  assert (Hi : forall i, ax_step_injective up_line i).
  { intros i a b E. simpl in E. injection E. auto. }
  split; [| split; [exact Hi |]].
  - split; [| split; [exact Hg |]].
    + intros s i _. simpl. lia.
    + exists 0, [tt]. split; [reflexivity |]. unfold bp_le. simpl. discriminate.
  - intros all Hfin.
    assert (Hex : ax_exits (X := up_line) 0 tt) by (unfold ax_exits, bp_le; simpl; discriminate).
    exact (ax_growth_exit_merges (X := up_line) all 0 tt Hfin Hg Hex (Hi tt)).
Qed.

(** A clock, asked only whether it has ticked yet. *)
Definition ticked (n : nat) : latch_state := match n with 0 => open_both | S _ => closed_is end.

Theorem a_clock_asked_if_it_has_ticked_is_the_point : forall n,
  ticked (S n) = close (ticked n) close_is.
Proof. intros [| n]; reflexivity. Qed.

(** ** No parts, no fourth way, the only move, and the open edge *)

(** A part needs a place of its own.  However two parts are put in a point,
    they are in the same place, so nothing tells them apart by where they
    are: a point has no room for two parts. *)
Theorem a_point_has_no_room_for_two_parts : forall (where_is : bool -> place 0),
  proj1_sig (where_is true) = proj1_sig (where_is false).
Proof. intro where_is. apply zero_dimensions_have_one_place. Qed.

(** The only move a point has is onto itself: any move from its one place
    lands in that same place. *)
Theorem every_move_inside_a_point_lands_where_it_started :
  forall (move : place 0 -> place 0) (p : place 0), proj1_sig (move p) = proj1_sig p.
Proof. intros move p. apply zero_dimensions_have_one_place. Qed.

(** The edge's answer: none yet, yes the point is there, or no. *)
Definition answer (s : latch_state) : option bool :=
  match s with open_both => None | closed_is => Some true | closed_isnt => Some false end.

(** Whatever a point is, told by its place and its edge's answer, is one of
    three things.  A fourth would need something more to be told by, and with
    one place that something would be a part. *)
Theorem whatever_a_point_is_it_is_one_of_three : forall (S : Type)
  (what : list nat -> option bool -> S) (p : place 0) (a : option bool),
  In (what (proj1_sig p) a) [what [] None; what [] (Some true); what [] (Some false)].
Proof.
  intros S what [v Hv] a. simpl. destruct v; [| discriminate].
  destruct a as [[|]|]; simpl; auto.
Qed.

(** The nothing before the point: the one place, with nothing answered. *)
Definition nothing_is : list nat * option bool := ([], None).

(** With its edge open, anything told about a point by its place and its edge
    comes out the same as for the nothing.  Once a point is described by its
    place and its edge's answer, this holds by computation: the open point's
    description is the nothing's. *)
Theorem with_its_edge_open_a_point_reads_as_nothing : forall (S : Type)
  (tell : list nat * option bool -> S) (p : place 0),
  tell (proj1_sig p, answer open_both) = tell nothing_is.
Proof. intros S tell [v Hv]. simpl. destruct v; [reflexivity | discriminate]. Qed.

(** Shut either way, it can be told from the nothing. *)
Theorem shut_it_can_be_told_from_nothing : forall p : place 0,
  (proj1_sig p, answer closed_is) <> nothing_is /\ (proj1_sig p, answer closed_isnt) <> nothing_is.
Proof. intro p. split; intro H; inversion H. Qed.

(** A whole that no list holds, made of a part a list holds and whatever is
    around it: then no list holds what is around it.  So when a record that
    stays makes the whole somewhere new every tick, and the machine is
    finite, the surroundings are what never run out. *)
Theorem a_finite_part_leaves_the_endlessness_outside : forall (M E : Type) (LM : list M),
  (forall m, In m LM) ->
  (~ exists L : list (M * E), forall x, In x L) ->
  ~ exists LE : list E, forall e, In e LE.
Proof.
  intros M E LM HM Hno [LE HE]. apply Hno. exists (list_prod LM LE).
  intros [m e]. apply in_prod; auto.
Qed.

(** ** What doesn't keep the road *)

(** A clock beside the point that ticks the same way whichever road the
    point came by lands open and shut, with the same reading on the clock, on
    one next state: it keeps nothing about the road. *)
Theorem a_clock_that_ticks_the_same_on_both_roads_keeps_nothing :
  forall (E : Type) (tick : E -> E) (c : closing) (e : E),
  let step := fun (x : latch_state * E) => (close (fst x) c, tick (snd x)) in
  step (open_both, e) = step (close open_both c, e) /\ open_both <> close open_both c.
Proof. intros E tick c e step. destruct c; split; try reflexivity; discriminate. Qed.

(** The tally is such a clock: one more mark on every move, on either road.
    Open with n marks and shut with n marks both go to shut with n + 1. *)
Theorem the_tally_does_not_keep_the_road : forall (c : closing) (n : nat),
  let step := fun (x : latch_state * nat) => (close (fst x) c, S (snd x)) in
  step (open_both, n) = step (close open_both c, n) /\ open_both <> close open_both c.
Proof. intros c n. exact (a_clock_that_ticks_the_same_on_both_roads_keeps_nothing nat S c n). Qed.

(** ** One way to be *)

Definition one_way : AxSys nat nat_pre :=
  mk_axsys nat nat_pre unit unit (fun _ _ => tt) (fun _ => 1) (fun _ => 0).

Theorem one_way_to_be_is_not_a_thiele_machine : forall starts, ~ ax_thiele one_way starts.
Proof.
  intro starts. apply flat_is_not_thiele. intros s i. apply nat_pre_le. simpl. lia.
Qed.

(** ** Any Thiele machine, asked one question *)

Section AnyMachine.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable starts : ax_state A P X -> Prop.

Lemma a_run_from_no_to_yes_crosses : forall (q : ax_state A P X -> bool) tr s,
  q s = false -> q (ax_run tr s) = true ->
  exists i t, q t = false /\ q (ax_step A P X t i) = true.
Proof.
  induction tr as [| i rest IH]; intros s H0 H1; simpl in H1.
  - rewrite H0 in H1. discriminate.
  - destruct (q (ax_step A P X s i)) eqn:E.
    + exists i, s. split; [exact H0 | exact E].
    + exact (IH _ E H1).
Qed.

(** Over any order, ask a Thiele machine one yes-or-no question: is it at
    least as settled as [a]?  Some move takes a no to a yes, and that move,
    like every move, keeps every yes at yes. *)
Theorem every_thiele_machine_asked_yes_or_no_has_the_latch_move :
  ax_thiele X starts ->
  exists (a : A) (i : ax_instr A P X),
    (exists s, ~ bp_le P a (ax_rec A P X s) /\
               bp_le P a (ax_rec A P X (ax_step A P X s i))) /\
    (forall s, bp_le P a (ax_rec A P X s) ->
               bp_le P a (ax_rec A P X (ax_step A P X s i))).
Proof.
  intros [_ [Hg [s0 [tr [_ Hnot]]]]].
  set (a := ax_rec A P X (ax_run tr s0)).
  set (q := fun s => bp_leb A P a (ax_rec A P X s)).
  assert (H0 : q s0 = false).
  { unfold q. destruct (bp_leb A P a (ax_rec A P X s0)) eqn:E; [| reflexivity].
    exfalso. apply Hnot. exact E. }
  assert (H1 : q (ax_run tr s0) = true) by (unfold q; apply bp_refl).
  destruct (a_run_from_no_to_yes_crosses q tr s0 H0 H1) as [i [t [Ht Hti]]].
  exists a, i. split.
  - exists t. unfold bp_le. split; [unfold q in Ht; rewrite Ht; discriminate | exact Hti].
  - intros u Hu. exact (bp_trans A P _ _ _ Hu (Hg u i)).
Qed.

End AnyMachine.

(** * Every result, checked *)
Print Assumptions zero_dimensions_have_one_place.
Print Assumptions the_place_tells_nothing.
Print Assumptions a_line_has_endless_room.
Print Assumptions three_ways_to_be.
Print Assumptions settling_lands_two_arrows_on_one.
Print Assumptions however_it_moves_two_arrows_meet.
Print Assumptions the_charge_lands_on_a_merge.
Print Assumptions going_in_obeys_the_rules.
Print Assumptions the_point_is_a_thiele_machine.
Print Assumptions at_price_zero_it_is_not_a_thiele_machine.
Print Assumptions the_toll_inside_the_point_is_the_merge_price.
Print Assumptions the_point_read_shut_or_not_is_the_latch.
Print Assumptions the_two_shut_ways_are_mirror_images.
Print Assumptions every_run_of_the_point_has_a_mirror_run.
Print Assumptions going_up_pays_in_room.
Print Assumptions a_clock_asked_if_it_has_ticked_is_the_point.
Print Assumptions one_way_to_be_is_not_a_thiele_machine.
Print Assumptions every_thiele_machine_asked_yes_or_no_has_the_latch_move.
Print Assumptions a_clock_that_ticks_the_same_on_both_roads_keeps_nothing.
Print Assumptions the_tally_does_not_keep_the_road.
Print Assumptions a_point_has_no_room_for_two_parts.
Print Assumptions every_move_inside_a_point_lands_where_it_started.
Print Assumptions whatever_a_point_is_it_is_one_of_three.
Print Assumptions with_its_edge_open_a_point_reads_as_nothing.
Print Assumptions shut_it_can_be_told_from_nothing.
Print Assumptions a_finite_part_leaves_the_endlessness_outside.

(** Both sides use the edge already defined in this chapter. *)
Module Cut.
Section Side.
Variable B : Type.
Definition state := (B * latch_state)%type.
Definition command := ((B -> B) + closing)%type.
Definition move (s : state) (i : command) : state :=
  match i with inl f => (f (fst s), snd s) | inr c => (fst s, close (snd s) c) end.
Definition system := mk_axsys bool two_pre state command move
  (fun i => match i with inl _ => 0 | inr _ => 1 end)
  (fun s => is_closed (snd s)).
Definition starts (s : state) := snd s = open_both.
Theorem side_member_iff_place : ax_thiele system starts <-> inhabited B.
Proof.
  split.
  - intros [_ [_ [[u e] _]]]. exact (inhabits u).
  - intros [u]. split; [|split].
    + intros [v e] [f|c] H.
      * exfalso. apply H. apply bp_le_refl.
      * simpl. lia.
    + intros [v e] [f|c]; destruct e; try destruct c; reflexivity.
    + exists (u,open_both), [inr close_is]. split; [reflexivity|discriminate].
Qed.
End Side.

Theorem both_sides (U : Type) (D : U -> Prop) :
  (ax_thiele (system {u | D u}) (starts _) /\
   ax_thiele (system {u | ~ D u}) (starts _)) <->
  ((exists u, D u) /\ (exists u, ~ D u)).
Proof.
  rewrite !side_member_iff_place. split.
  - intros [[[u Hu]] [[v Hv]]]. eauto.
  - intros [[u Hu] [v Hv]]. split; constructor; eauto.
Qed.

Definition guarded {U} {D : U -> Prop} (dec : forall u, {D u}+{~D u})
    (f : U -> U) (s : {u | D u}) : {u | D u} :=
  match dec (f (proj1_sig s)) with
  | left H => exist _ _ H | right _ => s end.
Lemma rejected_crossing {U D} dec f (s : {u : U | D u}) :
  ~ D (f (proj1_sig s)) -> guarded dec f s = s.
Proof. unfold guarded. destruct (dec _); tauto. Qed.

Example vertical_point_outside_plane :
  (0,0,1) <> (0,0,0) /\ forall x y : nat, (x,y,0) <> (0,0,1).
Proof. split; congruence. Qed.
End Cut.

(** The point projection and its strict extensions through every finite level. *)
Module RelativePoint.
Section Projection.
Variables L C : Type.
Definition same_place (a b : L * C) := fst a = fst b.
Theorem at_one_place p (c d : C) : same_place (p,c) (p,d).
Proof. reflexivity. Qed.
Theorem ambiguous_contents (legal : L -> C -> Prop) p q c :
  legal p c -> legal q c -> p <> q ->
  ~ exists decode : C -> L, forall l x, legal l x -> decode x = l.
Proof. intros Hp Hq Hne [f H]. apply Hne. transitivity (f c); [symmetry; exact (H p c Hp) | exact (H q c Hq)]. Qed.
End Projection.

Definition machine := AxSys bool two_pre.
Definition state (X : machine) := ax_state bool two_pre X.
Definition instr (X : machine) := ax_instr bool two_pre X.
Definition outer (X : machine) : machine :=
  mk_axsys bool two_pre (state X * bool) (option (instr X))
    (fun s cmd => match cmd with
       | Some i => (ax_step bool two_pre X (fst s) i,snd s)
       | None => (fst s,true) end)
    (fun cmd => match cmd with Some i => ax_cost bool two_pre X i | None => 1 end)
    snd.
Theorem outer_member X (x : state X) :
  ax_thiele (outer X) (fun s => s = (x,false)).
Proof.
  split; [|split].
  - intros [u b] [i|] H. exfalso; apply H; apply bp_le_refl. simpl; lia.
  - intros [u []] [i|]; reflexivity.
  - exists (x,false), [None]. split; [reflexivity|discriminate].
Qed.
Fixpoint shadow {I} (tr : list (option I)) : list I :=
  match tr with [] => [] | Some i :: rest => i :: shadow rest
                         | None :: rest => shadow rest end.
Lemma run_projects X tr (s : state (outer X)) :
  fst (ax_run (X:=outer X) tr s) = ax_run (X:=X) (shadow tr) (fst s).
Proof. revert s. induction tr as [|[i|] rest IH]; intros [u b]; simpl; auto. Qed.
Lemma lifted_run X tr (x : state X) b :
  ax_run (X:=outer X) (map (@Some _) tr) (x,b) = (ax_run (X:=X) tr x,b).
Proof. revert x. induction tr; simpl; auto. Qed.
Theorem strict_history_extension X tr (x : state X) :
  exists a b, shadow a = tr /\ shadow b = tr /\
    ax_run (X:=outer X) a (x,false) = (ax_run (X:=X) tr x,false) /\
    ax_run (X:=outer X) b (x,false) = (ax_run (X:=X) tr x,true).
Proof.
  exists (map (@Some _) tr), (None :: map (@Some _) tr).
  assert (E : shadow (map (@Some _) tr) = tr) by (induction tr; simpl; congruence).
  split; [exact E|]. split; [exact E|]. split.
  - apply lifted_run.
  - change (ax_run (X:=outer X) (map (@Some _) tr) (x,true) = (ax_run (X:=X) tr x,true)). apply lifted_run.
Qed.
Fixpoint level n : machine := match n with 0 => latch_sys | S k => outer (level k) end.
Fixpoint origin n : state (level n) :=
  match n as k return state (level k) with
  | 0 => false | S k => (origin k,false) end.
Theorem every_level_is_a_machine n : ax_thiele (level n) (fun s => s = origin n).
Proof. destruct n; [exact latch_is_thiele | apply outer_member]. Qed.
End RelativePoint.
Print Assumptions Cut.both_sides.
Print Assumptions RelativePoint.ambiguous_contents.
Print Assumptions RelativePoint.run_projects.
Print Assumptions RelativePoint.strict_history_extension.
Print Assumptions RelativePoint.every_level_is_a_machine.

(** Restriction without adding an edge, a move, or a price. *)
Module InheritedCut.
Section Ambient.
Variables (A : Type) (P : BPre A) (X : AxSys A P).
Local Notation S := (ax_state A P X).
Local Notation I := (ax_instr A P X).
Local Notation step := (ax_step A P X).
Local Notation read := (ax_rec A P X).
Variable B : S -> Prop.
Variable decide : forall s, {B s}+{~ B s}.
Definition local_state := {s : S | B s}.
Definition local_step (s : local_state) (i : I) :=
  Cut.guarded decide (fun x => step x i) s.
Definition local := mk_axsys A P local_state I local_step (ax_cost A P X)
  (fun s => read (proj1_sig s)).
Variable starts : S -> Prop.
Definition local_starts (s : local_state) := starts (proj1_sig s).
Inductive inside : S -> S -> Prop :=
| at_state x : B x -> inside x x
| follow x i y : B x -> inside (step x i) y -> inside x y.
Lemma inside_start x y : inside x y -> B x.
Proof. intros H; destruct H; auto. Qed.
Lemma erase_rejections tr s : inside (proj1_sig s) (proj1_sig (ax_run (X:=local) tr s)).
Proof.
  revert s. induction tr as [|i rest IH]; intros [x Hx].
  - apply at_state; auto.
  - change (inside x (proj1_sig (ax_run (X:=local) rest (local_step (exist B x Hx) i)))).
    unfold local_step,Cut.guarded; cbn [proj1_sig].
    destruct (decide (step x i)) as [Hy|N].
    + apply (follow _ i); [exact Hx|exact (IH (exist B _ Hy))].
    + exact (IH (exist B x Hx)).
Qed.
Lemma replay_inside x y (H : inside x y) : forall Hx : B x,
  exists tr, proj1_sig (ax_run (X:=local) tr (exist B x Hx)) = y.
Proof.
  induction H as [x Bx|x i y Bx H IH]; intro Hx.
  - exists []; reflexivity.
  - destruct (decide (step x i)) as [Hy|N] eqn:E.
    + destruct (IH Hy) as [tr R]. exists (i::tr).
      change (proj1_sig (ax_run (X:=local) tr (local_step (exist B x Hx) i)) = y).
      unfold local_step,Cut.guarded.
      cbn [proj1_sig]. rewrite E. exact R.
    + exfalso. apply N. eapply inside_start; exact H.
Qed.
Theorem inherited_membership (floor : ax_a2 (X:=X)) (grow : ax_grows (X:=X)) :
  ax_thiele local local_starts <->
  exists x y, starts x /\ inside x y /\ ~ bp_le P (read y) (read x).
Proof.
  split.
  - intros [_ [_ [s [tr [Hs R]]]]]. exists (proj1_sig s),(proj1_sig (ax_run (X:=local) tr s)).
    split; [exact Hs|]. split; [apply erase_rejections|exact R].
  - intros (x & y & Hstart & Hpath & Hraise). split; [|split].
    + intros [u Bu] i H. unfold ax_exits,local,local_step,Cut.guarded in H.
      cbn in H. destruct (decide (step u i)); cbn in H.
      * exact (floor u i H).
      * exfalso; apply H; apply bp_le_refl.
    + intros [u Bu] i. unfold local,local_step,Cut.guarded; cbn.
      destruct (decide (step u i)); cbn; [apply grow|apply bp_le_refl].
    + pose proof (inside_start _ _ Hpath) as Bx. destruct (replay_inside _ _ Hpath Bx) as [tr E].
      exists (exist B x Bx),tr. split; [exact Hstart|].
      change (~ bp_le P (read (proj1_sig (ax_run (X:=local) tr (exist B x Bx)))) (read x)).
      now rewrite E.
Qed.
End Ambient.
End InheritedCut.
Print Assumptions InheritedCut.inherited_membership.

Corollary latch_cut_has_no_local_raise (side : bool) :
  ~ ax_thiele
    (InheritedCut.local bool two_pre latch_sys
      (fun b => b = side) (fun b => Bool.bool_dec b side))
    (fun _ => True).
Proof.
  intros [_ [_ [[b B] [tr [_ R]]]]].
  set (t := ax_run (X:=InheritedCut.local bool two_pre latch_sys
    (fun b => b = side) (fun b => Bool.bool_dec b side)) tr
    (exist (fun u => u = side) b B)).
  change (~ bp_le two_pre (proj1_sig t) b) in R.
  apply R. rewrite (proj2_sig t), B. apply bp_le_refl.
Qed.
Print Assumptions latch_cut_has_no_local_raise.

(** Chapter zero's product dynamics.  The restrictions of F determine g
    and the missing image point b while the inside remains at q. *)
Module CoupledOutside.
Section Coupled.
Variables (P E : Type) (F : P * E -> P * E) (g : E -> E).
Variables (p q : P) (a b : E).
Hypothesis lossless : forall x y, F x = F y -> x = y.
Hypothesis fixed : forall e, F (q,e) = (q,g e).
Hypothesis entry : F (p,a) = (q,b).
Hypothesis different : p <> q.

Lemma outside_inj x y : g x = g y -> x = y.
Proof.
  intro H. assert (K : F (q,x) = F (q,y)) by (rewrite !fixed,H; reflexivity).
  now injection (lossless _ _ K).
Qed.
Lemma hole x : g x <> b.
Proof.
  intro H. assert (K : F (p,a) = F (q,x)) by (rewrite entry,fixed,H; reflexivity).
  apply different. now injection (lossless _ _ K).
Qed.
Definition layer n x := exists z, Nat.iter n g z = x.
Lemma shift n x : Nat.iter n g (g x) = g (Nat.iter n g x).
Proof. induction n; simpl; congruence. Qed.
Lemma cancel n x y : Nat.iter n g x = Nat.iter n g y -> x = y.
Proof. induction n; simpl; auto using outside_inj. Qed.
Lemma kept n x : layer n x -> layer n (g x).
Proof. intros [z <-]. exists (g z). apply shift. Qed.
Lemma nested n x : layer (S n) x -> layer n x.
Proof. intros [z <-]. exists (g z). apply shift. Qed.
Theorem exact_layer n : layer n (Nat.iter n g b) /\ ~layer (S n) (Nat.iter n g b).
Proof.
  split; [exists b; reflexivity|]. intros [z H]. simpl in H. rewrite <- shift in H.
  exact (hole _ (cancel _ _ _ H)).
Qed.

Lemma distinct_ticks n m : Nat.iter n g b = Nat.iter m g b -> n = m.
Proof.
  revert m. induction n as [|n IH]; intros [|m] H; simpl in H; auto.
  - exfalso; exact (hole _ (eq_sym H)).
  - exfalso; exact (hole _ H).
  - apply outside_inj in H. f_equal. now apply IH.
Qed.

(** A computable threshold on all outside states needs only equality
    against the finite initial orbit segment, even if the image of g
    has no supplied membership test. *)
Variable eqE : forall x y : E, {x=y}+{x<>y}.
Fixpoint seen (n : nat) (x : E) :=
  match n with
  | 0 => false
  | S k => if eqE x (Nat.iter k g b) then true else seen k x
  end.
Lemma seen_spec n x : seen n x = true <-> exists k, k < n /\ x = Nat.iter k g b.
Proof.
  induction n as [|n IH]; simpl.
  - split; [discriminate|intros [k [H _]]; lia].
  - destruct (eqE x (Nat.iter n g b)) as [Y|N].
    + split; [intros _; exists n; auto|auto].
    + rewrite IH. split; intros [k [H E0]]; exists k; split; auto; try lia.
      assert (k<>n) by congruence. lia.
Qed.
Definition passed n x := negb (seen n x).
Lemma passed_kept n x : passed n x = true -> passed n (g x) = true.
Proof.
  unfold passed. rewrite !negb_true_iff. intros old.
  destruct (seen n (g x)) eqn:G; [|reflexivity].
  apply seen_spec in G as [[|j] [J Same]].
  - exfalso; exact (hole x Same).
  - simpl in Same. apply outside_inj in Same.
    assert (seen n x = true) by (apply seen_spec; exists j; split; [lia|exact Same]).
    congruence.
Qed.
Lemma passed_on_orbit n j : passed n (Nat.iter j g b) = true <-> n <= j.
Proof.
  unfold passed. rewrite negb_true_iff. split.
  - intro H. destruct (Nat.le_gt_cases n j); auto.
    assert (seen n (Nat.iter j g b) = true) by (apply seen_spec; exists j; auto).
    congruence.
  - intro J. destruct (seen n (Nat.iter j g b)) eqn:X; auto.
    apply seen_spec in X as [k [K E0]]. apply distinct_ticks in E0. lia.
Qed.
Definition outside_sys n := mk_axsys bool two_pre E unit
  (fun x _ => g x) (fun _ => 1) (passed n).
Lemma outside_run n j x : ax_run (X:=outside_sys n) (repeat tt j) x = Nat.iter j g x.
Proof. revert x. induction j; intro x; simpl; auto. rewrite IHj. apply shift. Qed.
Theorem outside_is_thiele n : ax_thiele (outside_sys (S n)) (fun x => x=b).
Proof.
  split; [|split].
  - intros x u _; simpl; lia.
  - intros x u; apply two_le; apply passed_kept.
  - exists b,(repeat tt (S n)). split; [reflexivity|].
    change (~ bp_le two_pre (passed (S n) (ax_run (X:=outside_sys (S n)) (repeat tt (S n)) b)) (passed (S n) b)).
    rewrite outside_run.
    assert (Y : passed (S n) (Nat.iter (S n) g b) = true) by (apply passed_on_orbit; lia).
    assert (N : passed (S n) b = false).
    { destruct (passed (S n) b) eqn:Z; auto.
      change (passed (S n) (Nat.iter 0 g b) = true) in Z. apply passed_on_orbit in Z. lia. }
    rewrite Y,N; discriminate.
Qed.
End Coupled.
End CoupledOutside.
Print Assumptions CoupledOutside.kept.
Print Assumptions CoupledOutside.nested.
Print Assumptions CoupledOutside.exact_layer.
Print Assumptions CoupledOutside.distinct_ticks.
Print Assumptions CoupledOutside.outside_is_thiele.

(** The inside may depend on the surroundings before it shuts. Its projected
    instruction for a given outside value is the corresponding slice of F. *)
Module CoupledInside.
Section Inside.
Variables (P E:Type) (F:P*E->P*E) (p q:P) (a b:E).
Hypothesis fixed : forall e, fst (F (q,e))=q.
Hypothesis entry : F (p,a)=(q,b).
Hypothesis different : p<>q.
Variable shut_test : forall x:P, {x=q}+{x<>q}.
Definition shut x := if shut_test x then true else false.
Definition inside := mk_axsys bool two_pre P E
  (fun x e=>fst (F (x,e))) (fun _=>1) shut.
Lemma projected_merge : fst (F (p,a))=fst (F (q,a)) /\ p<>q.
Proof. rewrite entry,fixed. auto. Qed.
Lemma shut_spec x : shut x=true <-> x=q.
Proof. unfold shut. destruct (shut_test x); intuition discriminate. Qed.
Theorem inside_is_thiele : ax_thiele inside (fun x=>x=p).
Proof.
  split; [|split].
  - intros x e _. simpl; lia.
  - intros x e. apply two_le. change (shut x=true -> shut (fst (F (x,e)))=true).
    rewrite !shut_spec. intros ->. apply fixed.
  - exists p,[a]. split; auto. change (~bp_le two_pre (shut (fst (F (p,a)))) (shut p)).
    rewrite entry. simpl fst. rewrite two_le. intro H. apply different,shut_spec,H,shut_spec. reflexivity.
Qed.
End Inside.
End CoupledInside.
Print Assumptions CoupledInside.inside_is_thiele.

Module SettledRegion.
Section Region.
Variables (X:Type) (step:X->X) (Y:X->Prop) (a:X).
Hypothesis inj : forall x y, step x=step y -> x=y.
Hypothesis kept : forall x, Y x -> Y (step x).
Hypothesis crossing : ~Y a /\ Y (step a).
Definition image_at n x := exists z, Y z /\ Nat.iter n step z=x.
Lemma commute n x : Nat.iter n step (step x)=step (Nat.iter n step x).
Proof. induction n; simpl; congruence. Qed.
Lemma cancel n x y : Nat.iter n step x=Nat.iter n step y -> x=y.
Proof. induction n; simpl; auto using inj. Qed.
Theorem region_layers n :
  (forall x, image_at (S n) x -> image_at n x) /\
  (forall x, image_at n x -> image_at n (step x)) /\
  (image_at n (Nat.iter n step (step a)) /\
   ~ image_at (S n) (Nat.iter n step (step a))).
Proof.
  split.
  - intros x [z [Z <-]]. exists (step z); split; auto using commute.
  - split.
    + intros x [z [Z <-]]. exists (step z); split; auto using commute.
    + split.
      * exists (step a). tauto.
      * intros [z [Z H]]. simpl in H. rewrite <- commute in H.
        apply cancel,inj in H. subst. tauto.
Qed.
End Region.

Inductive phase := opened | left_shut | right_shut.
Definition tick (s:phase*nat) :=
  match s with
  | (opened,O) => (right_shut,O)
  | (opened,S n) => (opened,n)
  | (left_shut,n) => (left_shut,n)
  | (right_shut,n) => (right_shut,S n)
  end.
Definition backward (s:phase*nat) :=
  match s with
  | (opened,n) => (opened,S n)
  | (left_shut,n) => (left_shut,n)
  | (right_shut,O) => (opened,O)
  | (right_shut,S n) => (right_shut,n)
  end.
Lemma tick_bijection s : backward (tick s)=s /\ tick (backward s)=s.
Proof. destruct s as [[] []]; split; reflexivity. Qed.
Definition settled (s:phase*nat) := fst s<>opened.
Theorem projection_hides_hole :
  tick (opened,0)=(right_shut,0) /\
  (forall z, settled z -> settled (tick z)) /\
  ~image_at _ tick settled 1 (right_shut,0) /\
  (forall n, exists s, image_at _ tick settled 1 s /\ snd s=n).
Proof.
  split; [reflexivity|]. split; [intros [[] []]; simpl; unfold settled; simpl; congruence|].
  split.
  - intros [[[] []] [H E]]; simpl in *; try discriminate; now apply H.
  - intro n. exists (left_shut,n). split; [exists (left_shut,n); split|]; try reflexivity.
    unfold settled; discriminate.
Qed.
End SettledRegion.
Print Assumptions SettledRegion.region_layers.
Print Assumptions SettledRegion.projection_hides_hole.

Module FiniteSettledOutside.
Section Coupled.
Variables (P E:Type) (F:P*E->P*E).
Variables (ys:list P) (next:P->E->P) (g:E->E) (p q:P) (a b:E).
Hypothesis distinct : NoDup ys.
Hypothesis entry : F (p,a)=(q,b).
Hypothesis crossing : ~In p ys /\ In q ys.
Hypothesis inj : forall x z,F x=F z -> x=z.
Hypothesis stay : forall y e, In y ys -> In (next y e) ys.
Hypothesis common : forall y e, In y ys -> F (y,e)=(next y e,g e).

Lemma onto_fiber e y : In y ys -> exists z, In z ys /\ next z e=y.
Proof.
  set (h:=fun z=>next z e).
  assert (injY:forall x z,In x ys->In z ys->h x=h z->x=z).
  { intros x z X Z I. assert (H:F (x,e)=F (z,e)) by (rewrite !common by auto; now rewrite I || f_equal).
    now injection (inj _ _ H). }
  assert (nd:forall l, incl l ys -> NoDup l -> NoDup (map h l)).
  { intros l L D; induction D as [|x xs absent D IH]; simpl; constructor.
    - intro H. apply in_map_iff in H as [z [E0 Z]].
      assert (z=x) by (apply injY; [apply L; right|apply L; left|]; auto).
      congruence.
    - apply IH. intros z Z. apply L. now right. }
  assert (forward:incl (map h ys) ys).
  { intros z Z. apply in_map_iff in Z as [x [<- X]]. apply stay,X. }
  assert (back:incl ys (map h ys)).
  { apply NoDup_length_incl; [apply nd; auto using incl_refl|rewrite map_length; lia|exact forward]. }
  intro Y. specialize (back _ Y). apply in_map_iff in back as [z [H Z]]. exists z; auto.
Qed.
Theorem outside_after_finite_settlement :
  (forall x z,g x=g z -> x=z) /\ forall x, g x<>b.
Proof.
  destruct crossing as [out Q]. split.
  - intros x z H. destruct (onto_fiber x q Q) as [u [U A]].
    destruct (onto_fiber z q Q) as [v [V B]].
    assert (K:F (u,x)=F (v,z)) by (rewrite !common by auto; now rewrite A,B,H).
    now injection (inj _ _ K).
  - intros x H. destruct (onto_fiber x q Q) as [u [U A]].
    assert (K:F (u,x)=F (p,a)) by (rewrite common,entry by auto; now rewrite A,H).
    apply inj in K. injection K; intros; subst; contradiction.
Qed.
End Coupled.
End FiniteSettledOutside.
Print Assumptions FiniteSettledOutside.outside_after_finite_settlement.

(** An infinite settled set can absorb the entire new distinction itself. *)
Definition phase_advance (s:option nat*unit) : option nat*unit :=
  match fst s with None=>(Some 0,tt) | Some n=>(Some (S n),tt) end.
Definition in_settled (s:option nat*unit) := exists n, fst s=Some n.
Theorem singleton_outside_with_infinite_settled_region :
  (forall x z, phase_advance x=phase_advance z -> x=z) /\
  (forall s,in_settled s -> in_settled (phase_advance s)) /\
  (~in_settled (None,tt) /\ in_settled (phase_advance (None,tt))) /\
  (forall s,snd (phase_advance s)=snd s).
Proof.
  split.
  - intros [[n|] []] [[m|] []] H; cbv [phase_advance fst] in H; congruence.
  - split.
    + intros [[n|] []] H; simpl; unfold in_settled; simpl; eauto.
    + split.
      * split; [intros [n E]; discriminate|exists 0; reflexivity].
      * intros [[n|] []]; reflexivity.
Qed.
Print Assumptions singleton_outside_with_infinite_settled_region.
