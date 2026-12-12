(** RecordPoints: how many two-point records a record needs.

    A finite order is a kernel preorder (BPre A) read on a list [elems] of
    its points.  k latches side by side are k coordinates A -> bool; the
    product order on them is [cube_le].  Two maps of the order into k
    latches, and two different least k:

      strict map       monotone, and a strict raise stays a strict raise.
                       The least k is the HEIGHT: the number of raises on
                       the longest chain.
                         height_iff_strict_latches
      order-embedding  x <= y exactly when every coordinate agrees.  The
                       least k is the least number of up-sets that separate
                       the order.
                         embeds_iff_separating_upsets

    Results (closed):
      embeds_iff_separating_upsets      an embedding into k latches is k
                                        up-sets that separate the points.
      join_dense_embeds, threshold_embedding, above_floor_join_dense
                                        thresholds "a <= record" at a
                                        join-dense list of points embed;
                                        every point is one; the points off
                                        the floor are enough.
      irreducibles_join_dense, irreducibles_in_every_threshold_family,
      threshold_families_need_the_irreducibles
                                        the join-irreducible points are
                                        join-dense, and every family of
                                        thresholds that separates holds
                                        each of them.
      strict_latches_bound_chains       k latches under a strict map bound
                                        every chain by k raises.
      chain_bound_gives_strict_latches  and a bound h on the chains gives a
                                        strict map into h latches (rank).
      height_iff_strict_latches, finite_order_has_a_height
      embedding_needs_height            an embedding has at least as many
                                        latches as the longest chain has
                                        raises.
      latches_exact_when_chain_meets_thresholds
                                        when a join-dense list is as long as
                                        a chain, both numbers are equal.
      incomparable_pair_needs_two       two points apart need two latches,
                                        whatever the height.
      raises_bounded_by_latches, raises_bounded_by_height
                                        a run of a growing record makes at
                                        most that many strict raises.
      threshold_views_are_latches       each threshold of a record that
                                        obeys toll and permanence is a
                                        two-point record that obeys both.
      chain_needs_exactly_its_raises    the chain 0 < 1 < ... < n: n and n.
      point_needs_two_latches_one_raise the three-state point: two latches
                                        to embed it, one raise on any chain.
      thresholds_can_need_more_than_latches
                                        four points, all join-irreducible:
                                        thresholds need four latches, three
                                        latches of another kind embed it.
      latches_tell_apart_at_most        an embedding into k latches holds at
                                        most 2^k points pairwise apart.
      preorder_lift_raises_bounded      the lift over a finite order makes
                                        at most height-many strict raises on
                                        any run, and pays for each.

    Not proved here: the classical results this sits beside, namely
    Birkhoff's representation of finite distributive lattices, Dilworth's
    chain decomposition and Sperner's bound for antichains. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore.
From Kernel Require Import ShadowLift.
From Kernel Require Import Rewind.
From Kernel Require Import PreorderShadow.

Section Points.

Variable A : Type.
Variable P : BPre A.
Variable elems : list A.

(** A strict raise. *)
Definition slt (x y : A) : Prop := bp_le P x y /\ ~ bp_le P y x.
Definition sltb (x y : A) : bool := bp_leb A P x y && negb (bp_leb A P y x).

Lemma sltb_slt : forall x y, sltb x y = true <-> slt x y.
Proof.
  intros x y. unfold sltb, slt, bp_le.
  destruct (bp_leb A P x y), (bp_leb A P y x); simpl; split; intro H.
  - discriminate.
  - destruct H as [_ H]. exfalso. apply H. reflexivity.
  - split; [reflexivity | discriminate].
  - reflexivity.
  - discriminate.
  - destruct H as [H _]. discriminate.
  - discriminate.
  - destruct H as [H _]. discriminate.
Qed.

(** * k latches side by side *)

(** The product order on the coordinates. *)
Definition cube_le (us : list (A -> bool)) (x y : A) : Prop :=
  forall u, In u us -> u x = true -> u y = true.

Definition monotone (us : list (A -> bool)) : Prop :=
  forall x y, In x elems -> In y elems -> bp_le P x y -> cube_le us x y.

(** Order-embedding. *)
Definition embeds (us : list (A -> bool)) : Prop :=
  forall x y, In x elems -> In y elems -> (bp_le P x y <-> cube_le us x y).

(** Strict map: monotone, and strict raises stay strict. *)
Definition strict (us : list (A -> bool)) : Prop :=
  monotone us /\
  forall x y, In x elems -> In y elems -> slt x y -> ~ cube_le us y x.

Lemma embeds_strict : forall us, embeds us -> strict us.
Proof.
  intros us H. split.
  - intros x y Hx Hy Hle. apply (H x y Hx Hy). exact Hle.
  - intros x y Hx Hy [_ Hn] Hc. apply Hn. apply (H y x Hy Hx). exact Hc.
Qed.

Lemma cube_le_dec : forall us x y,
  cube_le us x y \/ exists u, In u us /\ u x = true /\ u y = false.
Proof.
  induction us as [| u us IH]; intros x y.
  - left. intros u [].
  - destruct (IH x y) as [H | [v [Hv [H1 H2]]]].
    + destruct (u x) eqn:Ex; destruct (u y) eqn:Ey.
      * left. intros v [<- | Hv]; [intros _; exact Ey | apply H; exact Hv].
      * right. exists u. split; [left; reflexivity | split; assumption].
      * left. intros v [<- | Hv]; [rewrite Ex; discriminate | apply H; exact Hv].
      * left. intros v [<- | Hv]; [rewrite Ex; discriminate | apply H; exact Hv].
    + right. exists v. split; [right; exact Hv | split; assumption].
Qed.

(** An embedding into k latches is k up-sets that separate the points. *)
Definition upset (u : A -> bool) : Prop :=
  forall x y, In x elems -> In y elems -> bp_le P x y -> u x = true -> u y = true.

Definition separates (us : list (A -> bool)) : Prop :=
  forall x y, In x elems -> In y elems -> ~ bp_le P x y ->
    exists u, In u us /\ u x = true /\ u y = false.

Theorem embeds_iff_separating_upsets : forall us,
  embeds us <-> (forall u, In u us -> upset u) /\ separates us.
Proof.
  intro us. split.
  - intro H. split.
    + intros u Hu x y Hx Hy Hle. exact (proj1 (H x y Hx Hy) Hle u Hu).
    + intros x y Hx Hy Hn. destruct (cube_le_dec us x y) as [Hc | Hex]; [| exact Hex].
      exfalso. apply Hn. apply (H x y Hx Hy). exact Hc.
  - intros [Hup Hsep] x y Hx Hy. split.
    + intros Hle u Hu. exact (Hup u Hu x y Hx Hy Hle).
    + intro Hc. destruct (bp_leb A P x y) eqn:E; [exact E | exfalso].
      assert (Hn : ~ bp_le P x y) by (unfold bp_le; rewrite E; discriminate).
      destruct (Hsep x y Hx Hy Hn) as [u [Hu [H1 H2]]].
      rewrite (Hc u Hu H1) in H2. discriminate.
Qed.

(** * Thresholds *)

(** The latch of a point a: is a at or below the record? *)
Definition thr (G : list A) : list (A -> bool) := map (fun a x => bp_leb A P a x) G.

Lemma thr_length : forall G, length (thr G) = length G.
Proof. intro G. unfold thr. apply map_length. Qed.

Definition join_dense (G : list A) : Prop :=
  forall x y, In x elems -> In y elems -> ~ bp_le P x y ->
    exists g, In g G /\ bp_le P g x /\ ~ bp_le P g y.

Theorem join_dense_embeds : forall G, join_dense G -> embeds (thr G).
Proof.
  intros G HG x y Hx Hy. split.
  - intros Hle u Hu Hux. unfold thr in Hu. apply in_map_iff in Hu.
    destruct Hu as [a [<- Ha]]. exact (bp_le_trans P a x y Hux Hle).
  - intro Hc. destruct (bp_leb A P x y) eqn:E; [exact E | exfalso].
    assert (Hn : ~ bp_le P x y) by (unfold bp_le; rewrite E; discriminate).
    destruct (HG x y Hx Hy Hn) as [g [Hg [H1 H2]]]. apply H2.
    apply (Hc (fun x0 => bp_leb A P g x0)); [| exact H1].
    unfold thr. apply in_map_iff. exists g. split; [reflexivity | exact Hg].
Qed.

Theorem every_point_a_threshold : join_dense elems.
Proof.
  intros x y Hx Hy Hn. exists x. split; [exact Hx | split; [apply bp_le_refl | exact Hn]].
Qed.

(** Every finite order embeds in as many latches as it has points. *)
Theorem threshold_embedding : embeds (thr elems) /\ length (thr elems) = length elems.
Proof. split; [apply join_dense_embeds, every_point_a_threshold | apply thr_length]. Qed.

(** With a floor, the points off the floor are enough. *)
Theorem above_floor_join_dense : forall bot,
  (forall x, In x elems -> bp_le P bot x) ->
  join_dense (filter (fun a => negb (bp_leb A P a bot)) elems).
Proof.
  intros bot Hb x y Hx Hy Hn. exists x. split; [| split; [apply bp_le_refl | exact Hn]].
  apply filter_In. split; [exact Hx |]. apply negb_true_iff.
  destruct (bp_leb A P x bot) eqn:E; [| reflexivity].
  exfalso. apply Hn. exact (bp_le_trans P x bot y E (Hb y Hy)).
Qed.

(** * Chains and weights *)

Definition weight (us : list (A -> bool)) (x : A) : nat :=
  length (filter (fun u => u x) us).

Lemma weight_le_length : forall us x, weight us x <= length us.
Proof.
  intros us x. unfold weight. induction us as [| u us IH]; simpl; [lia |].
  destruct (u x); simpl; lia.
Qed.

Lemma weight_mono : forall us x y, cube_le us x y -> weight us x <= weight us y.
Proof.
  induction us as [| u us IH]; intros x y H; [unfold weight; simpl; lia |].
  assert (H' : cube_le us x y) by (intros v Hv; apply H; right; exact Hv).
  specialize (IH x y H'). unfold weight in *. simpl.
  destruct (u x) eqn:Ex.
  - rewrite (H u (or_introl eq_refl) Ex). simpl. lia.
  - destruct (u y); simpl; lia.
Qed.

Lemma weight_strict : forall us x y, cube_le us x y ->
  (exists u, In u us /\ u y = true /\ u x = false) -> weight us x < weight us y.
Proof.
  induction us as [| u us IH]; intros x y H [v [Hv [H1 H2]]]; [destruct Hv |].
  assert (H' : cube_le us x y) by (intros w Hw; apply H; right; exact Hw).
  pose proof (weight_mono us x y H') as Hm.
  destruct Hv as [<- | Hv].
  - unfold weight in *. simpl. rewrite H1, H2. simpl. lia.
  - pose proof (IH x y H' (ex_intro _ v (conj Hv (conj H1 H2)))) as IH'.
    unfold weight in *. simpl. destruct (u x) eqn:Ex.
    + rewrite (H u (or_introl eq_refl) Ex). simpl. lia.
    + destruct (u y); simpl; lia.
Qed.

(** A descending chain from x: each next point strictly below the last. *)
Fixpoint falls (x : A) (l : list A) : Prop :=
  match l with
  | [] => True
  | y :: l' => slt y x /\ falls y l'
  end.

(** Every chain in the order has at most h raises. *)
Definition chain_bound (h : nat) : Prop :=
  forall x l, In x elems -> incl l elems -> falls x l -> length l <= h.

Lemma strict_step : forall us, strict us ->
  forall x y, In x elems -> In y elems -> slt x y -> weight us x < weight us y.
Proof.
  intros us [Hm Hs] x y Hx Hy Hlt. apply weight_strict.
  - apply (Hm x y Hx Hy). exact (proj1 Hlt).
  - destruct (cube_le_dec us y x) as [Hc | Hex];
      [exfalso; exact (Hs x y Hx Hy Hlt Hc) | exact Hex].
Qed.

(** k latches under a strict map bound every chain by k raises. *)
Theorem strict_latches_bound_chains : forall us, strict us -> chain_bound (length us).
Proof.
  intros us Hs.
  assert (H : forall l x, In x elems -> incl l elems -> falls x l ->
                length l <= weight us x).
  { induction l as [| y l IH]; intros x Hx Hl Hf; [simpl; lia |].
    destruct Hf as [Hlt Hf].
    assert (Hy : In y elems) by (apply Hl; left; reflexivity).
    assert (Hl' : incl l elems) by (intros z Hz; apply Hl; right; exact Hz).
    specialize (IH y Hy Hl' Hf).
    pose proof (strict_step us Hs y x Hy Hx Hlt). simpl. lia. }
  intros x l Hx Hl Hf. pose proof (H l x Hx Hl Hf).
  pose proof (weight_le_length us x). lia.
Qed.

(** * Rank: the longest chain below a point *)

Fixpoint best (f : A -> nat) (x : A) (l : list A) : nat :=
  match l with
  | [] => 0
  | y :: l' => if sltb y x then Nat.max (S (f y)) (best f x l') else best f x l'
  end.

Fixpoint rkf (n : nat) (x : A) : nat :=
  match n with
  | 0 => 0
  | S n' => best (rkf n') x elems
  end.

Lemma best_ge : forall f x l y, In y l -> sltb y x = true -> S (f y) <= best f x l.
Proof.
  induction l as [| z l IH]; intros y Hy Hlt; [destruct Hy |]. cbn [best].
  destruct Hy as [-> | Hy].
  - rewrite Hlt. lia.
  - specialize (IH y Hy Hlt). destruct (sltb z x); lia.
Qed.

Lemma best_attained : forall f x l,
  best f x l = 0 \/ exists y, In y l /\ sltb y x = true /\ best f x l = S (f y).
Proof.
  induction l as [| z l IH]; [left; reflexivity |]. cbn [best].
  destruct (sltb z x) eqn:E.
  - right. destruct (Nat.max_spec (S (f z)) (best f x l)) as [[Hlt Hm] | [_ Hm]].
    + destruct IH as [H0 | [y [Hy [Hl He]]]]; [lia |].
      exists y. split; [right; exact Hy | split; [exact Hl | rewrite Hm; exact He]].
    + exists z. split; [left; reflexivity | split; [exact E | exact Hm]].
  - destruct IH as [H0 | [y [Hy [Hl He]]]]; [left; exact H0 |].
    right. exists y. split; [right; exact Hy | split; assumption].
Qed.

Lemma best_mono : forall f x x' l,
  (forall y, sltb y x = true -> sltb y x' = true) -> best f x l <= best f x' l.
Proof.
  intros f x x' l H. induction l as [| z l IH]; cbn [best]; [lia |].
  destruct (sltb z x) eqn:E.
  - rewrite (H z E). lia.
  - destruct (sltb z x'); lia.
Qed.

Lemma rkf_chain : forall n x,
  exists l, incl l elems /\ falls x l /\ length l = rkf n x.
Proof.
  induction n as [| n IH]; intro x.
  - exists []. split; [intros z [] | split; [exact I | reflexivity]].
  - change (rkf (S n) x) with (best (rkf n) x elems).
    destruct (best_attained (rkf n) x elems) as [H0 | [y [Hy [Hl He]]]].
    + exists []. rewrite H0. split; [intros z [] | split; [exact I | reflexivity]].
    + destruct (IH y) as [l [Hi [Hf Hlen]]]. exists (y :: l). rewrite He.
      split; [| split].
      * intros z [<- | Hz]; [exact Hy | apply Hi; exact Hz].
      * split; [apply sltb_slt; exact Hl | exact Hf].
      * simpl. rewrite Hlen. reflexivity.
Qed.

Lemma rkf_min : forall n m x, Nat.min n (rkf m x) <= rkf n x.
Proof.
  induction n as [| n IH]; intros m x; [simpl; lia |].
  destruct m as [| m]; [simpl; lia |].
  change (rkf (S m) x) with (best (rkf m) x elems).
  change (rkf (S n) x) with (best (rkf n) x elems).
  destruct (best_attained (rkf m) x elems) as [H0 | [y [Hy [Hl He]]]].
  - rewrite H0. lia.
  - rewrite He. pose proof (IH m y). pose proof (best_ge (rkf n) x elems y Hy Hl). lia.
Qed.

Lemma rkf_mono : forall n x x', bp_le P x x' -> rkf n x <= rkf n x'.
Proof.
  intros [| n] x x' H; [simpl; lia |]. simpl. apply best_mono. intros y Hy.
  apply sltb_slt in Hy. apply sltb_slt. destruct Hy as [H1 H2]. split.
  - exact (bp_le_trans P y x x' H1 H).
  - intro H3. apply H2. exact (bp_le_trans P x x' y H H3).
Qed.

(** A bound h on the chains gives a strict map into h latches: latch i is
    "the rank is at least i". *)
Theorem chain_bound_gives_strict_latches : forall h,
  chain_bound h -> exists us, length us = h /\ strict us.
Proof.
  intros h Hb.
  assert (Hle : forall n x, In x elems -> rkf n x <= h).
  { intros n x Hx. destruct (rkf_chain n x) as [l [Hi [Hf Hlen]]].
    rewrite <- Hlen. exact (Hb x l Hx Hi Hf). }
  assert (Hst : forall x y, In x elems -> In y elems -> slt x y -> rkf h x < rkf h y).
  { intros x y Hx Hy Hlt.
    pose proof (best_ge (rkf h) y elems x Hx (proj2 (sltb_slt x y) Hlt)) as H1.
    change (best (rkf h) y elems) with (rkf (S h) y) in H1.
    pose proof (Hle (S h) y Hy) as H2. pose proof (rkf_min h (S h) y) as H3. lia. }
  exists (map (fun i x => Nat.leb i (rkf h x)) (seq 1 h)).
  split; [rewrite map_length, seq_length; reflexivity |]. split.
  - intros x y Hx Hy Hle' u Hu Hux. apply in_map_iff in Hu. destruct Hu as [i [<- Hi]].
    cbv beta in *. apply Nat.leb_le in Hux. apply Nat.leb_le.
    pose proof (rkf_mono h x y Hle'). lia.
  - intros x y Hx Hy Hlt Hc.
    pose proof (Hst x y Hx Hy Hlt) as H1. pose proof (Hle h y Hy) as H2.
    assert (Hin : In (fun x0 => Nat.leb (rkf h y) (rkf h x0))
                     (map (fun i x0 => Nat.leb i (rkf h x0)) (seq 1 h))).
    { apply in_map_iff. exists (rkf h y). split; [reflexivity | apply in_seq; lia]. }
    pose proof (Hc _ Hin (Nat.leb_refl _)) as H3. cbv beta in H3.
    apply Nat.leb_le in H3. lia.
Qed.

(** The height, exactly: the chains have at most h raises iff the order
    maps strictly into h latches. *)
Theorem height_iff_strict_latches : forall h,
  chain_bound h <-> exists us, length us = h /\ strict us.
Proof.
  intro h. split.
  - apply chain_bound_gives_strict_latches.
  - intros [us [<- Hs]]. apply strict_latches_bound_chains. exact Hs.
Qed.

Theorem finite_order_has_a_height : chain_bound (length elems).
Proof.
  pose proof (strict_latches_bound_chains (thr elems)
                (embeds_strict _ (join_dense_embeds elems every_point_a_threshold))) as H.
  rewrite thr_length in H. exact H.
Qed.

(** An embedding has at least as many latches as any chain has raises. *)
Theorem embedding_needs_height : forall us x l,
  embeds us -> In x elems -> incl l elems -> falls x l -> length l <= length us.
Proof. intros us x l He. apply (strict_latches_bound_chains us (embeds_strict us He)). Qed.

(** When a join-dense list is as long as a chain, the two numbers meet. *)
Theorem latches_exact_when_chain_meets_thresholds : forall G x l,
  join_dense G -> In x elems -> incl l elems -> falls x l -> length l = length G ->
  embeds (thr G) /\ length (thr G) = length G /\
  (forall us, embeds us -> length G <= length us) /\
  (forall us, strict us -> length G <= length us) /\
  chain_bound (length G).
Proof.
  intros G x l HG Hx Hl Hf Hlen.
  split; [apply join_dense_embeds; exact HG |]. split; [apply thr_length |].
  split; [| split].
  - intros us He. rewrite <- Hlen. exact (embedding_needs_height us x l He Hx Hl Hf).
  - intros us Hs. rewrite <- Hlen. exact (strict_latches_bound_chains us Hs x l Hx Hl Hf).
  - rewrite <- (thr_length G). apply strict_latches_bound_chains. apply embeds_strict.
    apply join_dense_embeds. exact HG.
Qed.

(** Two points apart need two latches, whatever the height. *)
Theorem incomparable_pair_needs_two : forall us a b,
  embeds us -> In a elems -> In b elems -> ~ bp_le P a b -> ~ bp_le P b a ->
  2 <= length us.
Proof.
  intros us a b He Ha Hb Hab Hba.
  destruct (proj2 (proj1 (embeds_iff_separating_upsets us) He) a b Ha Hb Hab)
    as [u [Hu [U1 U2]]].
  destruct (proj2 (proj1 (embeds_iff_separating_upsets us) He) b a Hb Ha Hba)
    as [v [Hv [V1 V2]]].
  destruct us as [| w [| w' us]]; [destruct Hu | | simpl; lia].
  destruct Hu as [<- | []]. destruct Hv as [<- | []]. congruence.
Qed.

(** * The join-irreducible points *)

(** x is join-irreducible: some y is not above x, yet above everything
    strictly below x.  The points strictly below x do not add up to x. *)
Definition irreducible (x : A) : Prop :=
  exists y, In y elems /\ ~ bp_le P x y /\
    forall z, In z elems -> slt z x -> bp_le P z y.

Definition irrb (x : A) : bool :=
  existsb (fun y => negb (bp_leb A P x y) &&
                    forallb (fun z => implb (sltb z x) (bp_leb A P z y)) elems) elems.

Lemma irrb_spec : forall x, irrb x = true <-> irreducible x.
Proof.
  intro x. unfold irrb, irreducible. rewrite existsb_exists. split.
  - intros [y [Hy H]]. apply andb_true_iff in H. destruct H as [H1 H2].
    apply negb_true_iff in H1. rewrite forallb_forall in H2.
    exists y. split; [exact Hy |]. split.
    + unfold bp_le. rewrite H1. discriminate.
    + intros z Hz Hlt. specialize (H2 z Hz). apply sltb_slt in Hlt.
      rewrite Hlt in H2. exact H2.
  - intros [y [Hy [H1 H2]]]. exists y. split; [exact Hy |].
    apply andb_true_iff. split.
    + apply negb_true_iff. destruct (bp_leb A P x y) eqn:E; [| reflexivity].
      exfalso. apply H1. exact E.
    + apply forallb_forall. intros z Hz. destruct (sltb z x) eqn:E; [| reflexivity].
      simpl. apply (H2 z Hz). apply sltb_slt. exact E.
Qed.

Definition irreducibles : list A := filter irrb elems.

Lemma filter_length_le : forall (p q : A -> bool) l,
  (forall z, p z = true -> q z = true) -> length (filter p l) <= length (filter q l).
Proof.
  intros p q l H. induction l as [| a l IH]; simpl; [lia |].
  destruct (p a) eqn:E; [rewrite (H a E); simpl; lia | destruct (q a); simpl; lia].
Qed.

Lemma filter_length_strict : forall (p q : A -> bool) l w,
  (forall z, p z = true -> q z = true) -> In w l -> q w = true -> p w = false ->
  length (filter p l) < length (filter q l).
Proof.
  intros p q l w H. induction l as [| a l IH]; intros Hw Hq Hp; [destruct Hw |]. simpl.
  destruct Hw as [-> | Hw].
  - rewrite Hq, Hp. simpl. pose proof (filter_length_le p q l H). lia.
  - specialize (IH Hw Hq Hp).
    destruct (p a) eqn:E; [rewrite (H a E); simpl; lia | destruct (q a); simpl; lia].
Qed.

Definition below (x : A) : nat := length (filter (fun z => sltb z x) elems).

Lemma below_strict : forall z x, In z elems -> slt z x -> below z < below x.
Proof.
  intros z x Hz Hlt. unfold below. apply (filter_length_strict _ _ elems z).
  - intros w Hw. apply sltb_slt in Hw. apply sltb_slt. destruct Hw as [W1 W2].
    destruct Hlt as [L1 L2]. split.
    + exact (bp_le_trans P w z x W1 L1).
    + intro H. apply W2. exact (bp_le_trans P z x w L1 H).
  - exact Hz.
  - apply sltb_slt. exact Hlt.
  - unfold sltb. destruct (bp_leb A P z z); reflexivity.
Qed.

Lemma descend : forall n x y, In x elems -> below x < n -> ~ bp_le P x y ->
  exists g, In g elems /\ bp_le P g x /\ ~ bp_le P g y /\
    (forall z, In z elems -> slt z g -> bp_le P z y).
Proof.
  induction n as [| n IH]; intros x y Hx Hn Hxy; [lia |].
  destruct (existsb (fun z => sltb z x && negb (bp_leb A P z y)) elems) eqn:E.
  - apply existsb_exists in E. destruct E as [z [Hz E]].
    apply andb_true_iff in E. destruct E as [E1 E2].
    apply sltb_slt in E1. apply negb_true_iff in E2.
    pose proof (below_strict z x Hz E1) as Hlt.
    assert (Hzy : ~ bp_le P z y) by (unfold bp_le; rewrite E2; discriminate).
    assert (Hzn : below z < n) by lia.
    destruct (IH z y Hz Hzn Hzy) as [g [Hg [G1 [G2 G3]]]].
    exists g. split; [exact Hg |].
    split; [exact (bp_le_trans P g z x G1 (proj1 E1)) |]. split; assumption.
  - exists x. split; [exact Hx |]. split; [apply bp_le_refl |]. split; [exact Hxy |].
    intros z Hz Hlt. destruct (bp_leb A P z y) eqn:Ez; [exact Ez | exfalso].
    assert (Ht : existsb (fun z => sltb z x && negb (bp_leb A P z y)) elems = true).
    { apply existsb_exists. exists z. split; [exact Hz |]. apply andb_true_iff.
      split; [apply sltb_slt; exact Hlt | rewrite Ez; reflexivity]. }
    congruence.
Qed.

(** The join-irreducible points are join-dense: their thresholds embed. *)
Theorem irreducibles_join_dense : join_dense irreducibles.
Proof.
  intros x y Hx Hy Hn.
  destruct (descend (S (below x)) x y Hx (Nat.lt_succ_diag_r _) Hn) as [g [Hg [G1 [G2 G3]]]].
  exists g. split; [| split; assumption]. apply filter_In. split; [exact Hg |].
  apply irrb_spec. exists y. split; [exact Hy | split; assumption].
Qed.

(** Every family of thresholds that separates holds each join-irreducible
    point, up to the equivalence of the order. *)
Theorem irreducibles_in_every_threshold_family : forall G,
  incl G elems -> join_dense G ->
  forall x, In x irreducibles -> exists g, In g G /\ bp_le P g x /\ bp_le P x g.
Proof.
  intros G HGe HG x Hx. apply filter_In in Hx. destruct Hx as [Hx Hi].
  apply irrb_spec in Hi. destruct Hi as [y [Hy [H1 H2]]].
  destruct (HG x y Hx Hy H1) as [g [Hg [G1 G2]]]. exists g.
  split; [exact Hg |]. split; [exact G1 |].
  destruct (bp_leb A P x g) eqn:E; [exact E | exfalso]. apply G2.
  apply (H2 g (HGe g Hg)). split; [exact G1 |]. unfold bp_le. rewrite E. discriminate.
Qed.

(** On a partial order listed without repeats: no family of thresholds that
    separates is shorter than the list of join-irreducible points. *)
Theorem threshold_families_need_the_irreducibles :
  bp_antisym P -> NoDup elems ->
  forall G, incl G elems -> join_dense G -> length irreducibles <= length G.
Proof.
  intros Ha Hnd G HGe HG. apply NoDup_incl_length; [apply NoDup_filter; exact Hnd |].
  intros x Hx.
  destruct (irreducibles_in_every_threshold_family G HGe HG x Hx) as [g [Hg [G1 G2]]].
  rewrite (Ha x g G2 G1). exact Hg.
Qed.

(** * Runs: how many strict raises a record can make *)

Section Runs.

Variable X : AxSys A P.
Hypothesis X_grows : ax_grows (X := X).
Hypothesis X_in : forall s, In (ax_rec A P X s) elems.

Theorem raises_bounded_by_latches : forall us, strict us ->
  forall tr s, ax_exit_count (X := X) tr s <= length us.
Proof.
  intros us Hs.
  assert (H : forall tr s,
            ax_exit_count (X := X) tr s + weight us (ax_rec A P X s) <=
            weight us (ax_rec A P X (ax_run (X := X) tr s))).
  { induction tr as [| i rest IH]; intro s; [simpl; lia |].
    specialize (IH (ax_step A P X s i)). simpl.
    destruct (bp_leb A P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s)) eqn:E.
    - pose proof (weight_mono us _ _
                    (proj1 Hs _ _ (X_in s) (X_in (ax_step A P X s i)) (X_grows s i))).
      lia.
    - assert (Hlt : slt (ax_rec A P X s) (ax_rec A P X (ax_step A P X s i))).
      { split; [apply X_grows | unfold bp_le; rewrite E; discriminate]. }
      pose proof (strict_step us Hs _ _ (X_in s) (X_in _) Hlt). lia. }
  intros tr s. pose proof (H tr s).
  pose proof (weight_le_length us (ax_rec A P X (ax_run (X := X) tr s))). lia.
Qed.

Theorem raises_bounded_by_height : forall h, chain_bound h ->
  forall tr s, ax_exit_count (X := X) tr s <= h.
Proof.
  intros h Hb tr s. destruct (chain_bound_gives_strict_latches h Hb) as [us [<- Hs]].
  apply raises_bounded_by_latches. exact Hs.
Qed.

End Runs.

End Points.

(** Each threshold of a record that obeys the toll and permanence is a
    two-point record that obeys both. *)
Theorem threshold_views_are_latches : forall (A : Type) (P : BPre A) (X : AxSys A P),
  ax_a2 (X := X) -> ax_grows (X := X) ->
  forall a, ax_a2 (X := ax_view X a) /\ ax_grows (X := ax_view X a).
Proof.
  intros A P X Ha Hg a. split; [apply ax_view_a2; exact Ha |].
  intros s i. apply (proj2 (two_le _ _)). intro H.
  exact (bp_le_trans P a _ _ H (Hg s i)).
Qed.

(** * The chain 0 < 1 < ... < n *)

Lemma falls_nat : forall n, falls nat nat_pre n (rev (seq 0 n)).
Proof.
  induction n as [| n IH]; [exact I |]. rewrite seq_S, rev_app_distr. simpl.
  split; [| exact IH].
  split; [apply nat_pre_le; lia | intro H; apply nat_pre_le in H; lia].
Qed.

Theorem chain_needs_exactly_its_raises : forall n,
  (exists us, length us = n /\ embeds nat nat_pre (seq 0 (S n)) us) /\
  (forall us, embeds nat nat_pre (seq 0 (S n)) us -> n <= length us) /\
  (forall us, strict nat nat_pre (seq 0 (S n)) us -> n <= length us) /\
  chain_bound nat nat_pre (seq 0 (S n)) n /\
  (In n (seq 0 (S n)) /\ incl (rev (seq 0 n)) (seq 0 (S n)) /\
   falls nat nat_pre n (rev (seq 0 n)) /\ length (rev (seq 0 n)) = n).
Proof.
  intro n.
  assert (HG : join_dense nat nat_pre (seq 0 (S n)) (seq 1 n)).
  { intros x y Hx Hy Hn. exists x. apply in_seq in Hx.
    assert (y < x).
    { destruct (Nat.le_gt_cases x y) as [H | H]; [| exact H].
      exfalso. apply Hn. apply nat_pre_le. exact H. }
    split; [apply in_seq; lia | split; [apply bp_le_refl | exact Hn]]. }
  assert (Hx : In n (seq 0 (S n))) by (apply in_seq; lia).
  assert (Hl : incl (rev (seq 0 n)) (seq 0 (S n))).
  { intros z Hz. apply in_rev in Hz. apply in_seq in Hz. apply in_seq. lia. }
  assert (Hlen : length (rev (seq 0 n)) = length (seq 1 n))
    by (rewrite rev_length, !seq_length; reflexivity).
  destruct (latches_exact_when_chain_meets_thresholds nat nat_pre (seq 0 (S n))
              (seq 1 n) n (rev (seq 0 n)) HG Hx Hl (falls_nat n) Hlen)
    as [E1 [E2 [E3 [E4 E5]]]].
  rewrite seq_length in E2, E3, E4, E5.
  split; [exists (thr nat nat_pre (seq 1 n)); split; assumption |].
  split; [exact E3 |]. split; [exact E4 |]. split; [exact E5 |].
  split; [exact Hx |]. split; [exact Hl |]. split; [apply falls_nat |].
  rewrite rev_length, seq_length. reflexivity.
Qed.

(** * The three-state point: two latches to embed it, one raise to run it *)

Definition point_elems : list latch_state := [open_both; closed_is; closed_isnt].

Lemma shut_strict :
  strict latch_state point_pre point_elems [fun x => negb (pt_leb x open_both)].
Proof.
  split.
  - intros x y _ _ Hle u [<- | []] Hu.
    destruct x, y; unfold bp_le in *; simpl in *; try reflexivity; discriminate.
  - intros x y _ _ [H1 H2] Hc. specialize (Hc _ (or_introl eq_refl)).
    destruct x, y; unfold bp_le in *; simpl in *; try discriminate;
      try (apply H2; reflexivity); discriminate (Hc eq_refl).
Qed.

Theorem point_needs_two_latches_one_raise :
  (exists us, length us = 2 /\ embeds latch_state point_pre point_elems us) /\
  (forall us, embeds latch_state point_pre point_elems us -> 2 <= length us) /\
  chain_bound latch_state point_pre point_elems 1 /\
  (exists us, length us = 1 /\ strict latch_state point_pre point_elems us).
Proof.
  split; [| split; [| split]].
  - exists (thr latch_state point_pre [closed_is; closed_isnt]). split; [reflexivity |].
    apply join_dense_embeds. intros x y Hx Hy Hn. exists x.
    split; [| split; [apply bp_le_refl | exact Hn]].
    destruct x; simpl; auto. exfalso. apply Hn. reflexivity.
  - intros us He.
    apply (incomparable_pair_needs_two latch_state point_pre point_elems us
             closed_is closed_isnt He); simpl; auto;
      unfold bp_le; simpl; discriminate.
  - exact (strict_latches_bound_chains latch_state point_pre point_elems _ shut_strict).
  - exists [fun x => negb (pt_leb x open_both)]. split; [reflexivity | exact shut_strict].
Qed.

(** * Counting: k latches tell at most 2^k points apart *)

Section Counting.

Variable A : Type.
Variable P : BPre A.
Variable elems : list A.

Definition vec (us : list (A -> bool)) (x : A) : list bool := map (fun u => u x) us.

Lemma vec_eq_cube : forall us x y, vec us x = vec us y -> cube_le A us x y.
Proof.
  induction us as [| u us IH]; intros x y E v Hv Hvx; [destruct Hv |].
  simpl in E. injection E as E1 E2. destruct Hv as [<- | Hv].
  - rewrite <- E1. exact Hvx.
  - exact (IH x y E2 v Hv Hvx).
Qed.

Fixpoint all_vecs (k : nat) : list (list bool) :=
  match k with
  | 0 => [[]]
  | S k' => map (cons true) (all_vecs k') ++ map (cons false) (all_vecs k')
  end.

Lemma all_vecs_length : forall k, length (all_vecs k) = 2 ^ k.
Proof.
  induction k as [| k IH]; [reflexivity |].
  cbn [all_vecs]. rewrite app_length, !map_length, IH. simpl. lia.
Qed.

Lemma all_vecs_In : forall v, In v (all_vecs (length v)).
Proof.
  induction v as [| b v IH]; [left; reflexivity |].
  cbn [all_vecs length]. apply in_or_app.
  destruct b; [left | right]; apply in_map; exact IH.
Qed.

(** Points pairwise not equivalent. *)
Definition apart (l : list A) : Prop :=
  ForallOrdPairs (fun x y => ~ (bp_le P x y /\ bp_le P y x)) l.

Theorem latches_tell_apart_at_most : forall us l,
  embeds A P elems us -> incl l elems -> apart l -> length l <= 2 ^ length us.
Proof.
  intros us l He Hl Hap.
  assert (Hnd : NoDup (map (vec us) l)).
  { induction Hap as [| x l Hx Hap IH]; [constructor |].
    assert (Hl' : incl l elems) by (intros z Hz; apply Hl; right; exact Hz).
    assert (Hxe : In x elems) by (apply Hl; left; reflexivity).
    simpl. constructor; [| exact (IH Hl')].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [y [E Hy]].
    rewrite Forall_forall in Hx. apply (Hx y Hy). split.
    - apply (He x y Hxe (Hl' y Hy)). apply vec_eq_cube. symmetry. exact E.
    - apply (He y x (Hl' y Hy) Hxe). apply vec_eq_cube. exact E. }
  rewrite <- (map_length (vec us) l), <- all_vecs_length.
  apply NoDup_incl_length; [exact Hnd |].
  intros v Hv. apply in_map_iff in Hv. destruct Hv as [x [<- _]].
  replace (length us) with (length (vec us x)) by (unfold vec; apply map_length).
  apply all_vecs_In.
Qed.

End Counting.

(** * The lift itself: at most height-many strict raises on any run *)

Theorem preorder_lift_raises_bounded :
  forall (B : Base) (A : Type) (P : BPre A) (C : Type) (e : C -> bs_st B -> bool)
         (up : C -> A -> A) (price : C -> nat) (elems : list A) (h : nat),
  (forall c r, bp_le P r (up c r)) ->
  (forall c r, ~ bp_le P (up c r) r -> price c >= 1) ->
  (forall a, In a elems) -> chain_bound A P elems h ->
  forall tr p,
    ax_exit_count (X := qlift B A P C e up price) tr p <= h /\
    ax_exit_count (X := qlift B A P C e up price) tr p <=
      ax_total (X := qlift B A P C e up price) tr.
Proof.
  intros B A P C e up price elems h Hup Hpr Hall Hb tr p. split.
  - apply (raises_bounded_by_height A P elems (qlift B A P C e up price)).
    + intros s m. apply (q_step_grows B A P C e up price Hup).
    + intro s. apply Hall.
    + exact Hb.
  - apply (preorder_cost_ge_raises B A P C e up price Hpr).
Qed.

(** * Thresholds against latches: four points, three latches *)

(** a below b and c; d apart from all three.  Every point is join-irreducible,
    so thresholds need four latches; three latches of another kind embed it. *)
Inductive four : Type := fa | fb | fc | fd.

Definition four_leb (x y : four) : bool :=
  match x, y with
  | fa, fa | fa, fb | fa, fc | fb, fb | fc, fc | fd, fd => true
  | _, _ => false
  end.

Definition four_pre : BPre four.
Proof.
  refine {| bp_leb := four_leb |}.
  - intros []; reflexivity.
  - intros [] [] []; simpl; auto.
Defined.

Definition four_elems : list four := [fa; fb; fc; fd].

Definition four_latches : list (four -> bool) :=
  [ (fun x => match x with fd => false | _ => true end);
    (fun x => match x with fb | fd => true | _ => false end);
    (fun x => match x with fc | fd => true | _ => false end) ].

Lemma four_antisym : bp_antisym four_pre.
Proof. intros [] [] H1 H2; unfold bp_le in *; simpl in *; try reflexivity; discriminate. Qed.

Lemma four_nodup : NoDup four_elems.
Proof. unfold four_elems. repeat constructor; simpl; intuition discriminate. Qed.

Theorem thresholds_can_need_more_than_latches :
  embeds four four_pre four_elems four_latches /\ length four_latches = 3 /\
  (forall G, incl G four_elems -> join_dense four four_pre four_elems G -> 4 <= length G).
Proof.
  split; [| split; [reflexivity |]].
  - intros x y _ _. split.
    + intros Hle u Hu. unfold bp_le in Hle. simpl in Hle. simpl in Hu.
      destruct Hu as [<- | [<- | [<- | []]]]; destruct x, y; simpl in *; intro Hux;
        first [reflexivity | discriminate Hux | discriminate Hle].
    + intro Hc. destruct (four_leb x y) eqn:E; [exact E | exfalso].
      pose proof (Hc _ (or_introl eq_refl)) as C1.
      pose proof (Hc _ (or_intror (or_introl eq_refl))) as C2.
      pose proof (Hc _ (or_intror (or_intror (or_introl eq_refl)))) as C3.
      destruct x, y; simpl in *; try discriminate E;
        first [discriminate (C1 eq_refl) | discriminate (C2 eq_refl) | discriminate (C3 eq_refl)].
  - intros G HGe HG.
    pose proof (threshold_families_need_the_irreducibles four four_pre four_elems
                  four_antisym four_nodup G HGe HG) as H.
    assert (E : length (irreducibles four four_pre four_elems) = 4) by reflexivity.
    rewrite E in H. exact H.
Qed.

Print Assumptions thresholds_can_need_more_than_latches.
Print Assumptions latches_tell_apart_at_most.
Print Assumptions preorder_lift_raises_bounded.

Print Assumptions embeds_iff_separating_upsets.
Print Assumptions join_dense_embeds.
Print Assumptions threshold_embedding.
Print Assumptions above_floor_join_dense.
Print Assumptions strict_latches_bound_chains.
Print Assumptions chain_bound_gives_strict_latches.
Print Assumptions height_iff_strict_latches.
Print Assumptions finite_order_has_a_height.
Print Assumptions embedding_needs_height.
Print Assumptions latches_exact_when_chain_meets_thresholds.
Print Assumptions incomparable_pair_needs_two.
Print Assumptions irreducibles_join_dense.
Print Assumptions irreducibles_in_every_threshold_family.
Print Assumptions threshold_families_need_the_irreducibles.
Print Assumptions raises_bounded_by_latches.
Print Assumptions raises_bounded_by_height.
Print Assumptions threshold_views_are_latches.
Print Assumptions chain_needs_exactly_its_raises.
Print Assumptions point_needs_two_latches_one_raise.
