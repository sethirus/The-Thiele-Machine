(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices, chances and watcher as hypotheses and uses only the Coq standard library,
   so it does not import the foundation chain.  It uses Coq's real numbers for the chances and
   the logarithm, and so the axioms the standard library builds them on. *)
(** Chapter six: the certainty count, for a whole run and for a watcher.

    The machine is any machine: states, moves, a step, and one price on each
    move.  The halving rule is chapter three's, restated from the kernel's
    ax_compression_priced (coq/kernel/foundation/AxMerge.v) with its cost
    called the price: a move priced c sends any list of distinct states onto
    at least 1 over 2 to the c as many ([halving_rule]).  A run is a list of moves, and what
    it costs is the sum of their prices ([total]).

    You don't know which state the machine started in: there are a few it
    could have been, a list [D] of distinct starts, each with its chance
    [p], the chances summing to one ([chances_on_the_starts]).  All counts
    are in halvings, logarithms to base two ([lg]).  For a reading f of the
    start, the chance of what f reads at x is the total chance of the
    starts f reads the same way ([chance]).  So [ends_alike x] is the
    chance the run ends where it ends from x.  The usual sums, written as
    averages over the start:

      not_known     what you didn't know about the start,
                    the sum of - p lg p.
      destroyed     what the run destroyed: what is still unknown about
                    the start once you know where it ended,
                    the sum of p lg (ends_alike / p).
      still_held    what the end state still holds: what knowing the end
                    tells you, the sum of - p lg ends_alike.

    [the_count_by_end_states] shows destroyed and still_held are the same
    numbers as the sums over end states that the Python check computes.

    The watcher keeps any function [obs] of the start. A window on
    every state along a fixed run is one such function.  What they still don't
    know about the start after looking is [left_to_the_watcher], and what
    they learned is how far looking took them down from not_known
    ([learned]).  Of that, [learned_and_held] is what the end state still
    holds of what they saw (the mutual information of the view and the
    end), and [learned_and_gone] is what of it is gone from the machine
    (what is still unknown about the view once the end is known).

      two_starts_that_land_together_met_at_a_paid_step
                                take two starts: if the run lands them on
                                the same state, some step of it sent two
                                different states to one, and under the
                                halving rule that step costs at least one.
      the_split                 not_known = destroyed + still_held.
      both_parts_are_not_negative
                                destroyed and still_held are each at least
                                zero.
      the_price_covered_what_was_destroyed
                                under the halving rule, destroyed is at most
                                what the run cost: one halving per unit.
      what_the_watcher_learned_is_a_fact_about_the_start
                                learned = the sum of - p lg (the chance of
                                what they saw); what they see depends only
                                on where the machine started.
      the_watcher_s_split       learned = learned_and_held + learned_and_gone,
                                both parts at least zero
                                ([the_part_still_held_is_not_negative],
                                [what_is_gone_was_destroyed]).
      what_is_gone_was_destroyed, what_is_gone_was_paid_for
                                what is gone of what they learned is at most
                                what the run destroyed, so under the halving
                                rule at most what the run cost.
      a_free_run_keeps_what_the_watcher_saw,
      a_free_run_keeps_everything_the_watcher_learned
                                a run that costs nothing lands no two starts
                                on one state, so the end state settles what
                                the watcher saw: nothing is gone, nothing
                                destroyed, and everything they learned is
                                still held in the machine.
      the_demon_s_watcher_learns_one_bit_and_the_machine_keeps_it
                                the demon on a sheet of paper: MEASURE at
                                price zero, the display starting blank on
                                either hidden bit, each with chance one
                                half; the watcher of the display learns one
                                bit and all of it is still held. *)

From Coq Require Import List Arith Lia Bool Reals Lra.
Import ListNotations.

(** * The machine, the halving rule, and a run *)

Section Machine.

Variables (St I : Type).
Variable step : St -> I -> St.
Variable price : I -> nat.
Variable eq_dec : forall a b : St, {a = b} + {a <> b}.

Fixpoint run (tr : list I) (s : St) : St :=
  match tr with
  | [] => s
  | i :: rest => run rest (step s i)
  end.

Fixpoint total (tr : list I) : nat :=
  match tr with
  | [] => 0
  | i :: rest => price i + total rest
  end.

Lemma total_app : forall l1 l2, total (l1 ++ l2) = total l1 + total l2.
Proof. induction l1 as [| i l1 IH]; intro l2; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma run_app : forall l1 l2 s, run (l1 ++ l2) s = run l2 (run l1 s).
Proof. induction l1 as [| i l1 IH]; intros l2 s; simpl; [reflexivity | apply IH]. Qed.

(** Chapter three's halving rule, from the kernel. *)
Definition image_size (i : I) (D : list St) : nat :=
  length (nodup eq_dec (map (fun t => step t i) D)).

Definition halving_rule : Prop :=
  forall i D, NoDup D -> length D <= 2 ^ price i * image_size i D.

Definition run_image (tr : list I) (D : list St) : list St := nodup eq_dec (map (run tr) D).

Lemma run_image_spec : forall tr D y, In y (run_image tr D) <-> exists s, In s D /\ run tr s = y.
Proof.
  intros tr D y. unfold run_image. rewrite nodup_In, in_map_iff.
  split; intros [s [H1 H2]]; exists s; split; assumption.
Qed.

Lemma run_image_step : forall i tr D,
  length (run_image tr (nodup eq_dec (map (fun s => step s i) D))) = length (run_image (i :: tr) D).
Proof.
  intros i tr D.
  apply Nat.le_antisymm; apply NoDup_incl_length; try apply NoDup_nodup;
    intros y Hy; apply run_image_spec in Hy as [x [Hx Hr]]; apply run_image_spec.
  - apply nodup_In, in_map_iff in Hx as [s [<- Hs]]. exists s. split; [exact Hs | exact Hr].
  - exists (step x i). split; [| exact Hr].
    apply nodup_In, in_map_iff. exists x. split; [reflexivity | exact Hx].
Qed.

Theorem the_halving_rule_along_a_run : halving_rule ->
  forall tr D, NoDup D -> length D <= 2 ^ total tr * length (run_image tr D).
Proof.
  intros Hh tr. induction tr as [| i tr IH]; intros D HD.
  - simpl. unfold run_image. simpl. rewrite map_id, nodup_fixed_point by exact HD. lia.
  - set (D1 := nodup eq_dec (map (fun s => step s i) D)).
    pose proof (Hh i D HD) as H1. unfold image_size in H1. fold D1 in H1.
    pose proof (IH D1 (NoDup_nodup _ _)) as H2. unfold D1 in H2.
    rewrite (run_image_step i tr D) in H2.
    simpl total. rewrite Nat.pow_add_r, <- Nat.mul_assoc.
    apply Nat.le_trans with (m := 2 ^ price i * length D1); [exact H1 |].
    apply Nat.mul_le_mono_l. exact H2.
Qed.

Lemma at_most_one_image : forall (f : St -> St) D z,
  (forall x, In x D -> f x = z) -> length (nodup eq_dec (map f D)) <= 1.
Proof.
  intros f D z Hz. change 1 with (length [z]).
  apply NoDup_incl_length; [apply NoDup_nodup |].
  intros y Hy. apply nodup_In, in_map_iff in Hy as [x [<- Hx]]. rewrite (Hz x Hx). left. reflexivity.
Qed.

(** Under the halving rule, a move that sends two states to one costs at
    least one. *)
Lemma a_merge_is_paid : halving_rule ->
  forall i x y, x <> y -> step x i = step y i -> 1 <= price i.
Proof.
  intros Hh i x y Hne Heq.
  assert (Hnd : NoDup [x; y]).
  { constructor; [simpl; intros [H | []]; congruence | constructor; [simpl; tauto | constructor]]. }
  pose proof (Hh i [x; y] Hnd) as H. unfold image_size in H.
  assert (Hle : length (nodup eq_dec (map (fun t => step t i) [x; y])) <= 1).
  { apply (at_most_one_image (fun t => step t i) [x; y] (step y i)).
    intros t [<- | [<- | []]]; [exact Heq | reflexivity]. }
  change (length [x; y]) with 2 in H.
  destruct (Nat.eq_dec (price i) 0) as [E | E]; [| lia].
  rewrite E, Nat.pow_0_r, Nat.mul_1_l in H. lia.
Qed.

Theorem two_starts_that_land_together_met_at_a_paid_step : halving_rule ->
  forall tr x y, x <> y -> run tr x = run tr y ->
    exists pre i post, tr = pre ++ i :: post /\ run pre x <> run pre y /\
      step (run pre x) i = step (run pre y) i /\ 1 <= price i.
Proof.
  intros Hh tr. induction tr as [| i tr IH]; intros x y Hne Hrun; simpl in Hrun; [congruence |].
  destruct (eq_dec (step x i) (step y i)) as [Hm | Hm].
  - exists [], i, tr. simpl. repeat split; [exact Hne | exact Hm |].
    exact (a_merge_is_paid Hh i x y Hne Hm).
  - destruct (IH (step x i) (step y i) Hm Hrun) as [pre [j [post [Htr [Hd [Hs Hp]]]]]].
    exists (i :: pre), j, post. simpl. rewrite Htr. repeat split; assumption.
Qed.

Lemma a_merge_costs_the_run : halving_rule ->
  forall tr x y, x <> y -> run tr x = run tr y -> 1 <= total tr.
Proof.
  intros Hh tr x y Hne Hrun.
  destruct (two_starts_that_land_together_met_at_a_paid_step Hh tr x y Hne Hrun)
    as [pre [i [post [Htr [_ [_ Hp]]]]]].
  rewrite Htr, total_app. simpl. lia.
Qed.

(** The starts in D that the run lands on y. *)
Definition fibre (tr : list I) (D : list St) (y : St) : list St :=
  filter (fun x => if eq_dec y (run tr x) then true else false) D.

Lemma fibre_bound : halving_rule ->
  forall tr D y, NoDup D -> length (fibre tr D y) <= 2 ^ total tr.
Proof.
  intros Hh tr D y HD.
  pose proof (the_halving_rule_along_a_run Hh tr (fibre tr D y) (NoDup_filter _ HD)) as H.
  assert (Hle : length (run_image tr (fibre tr D y)) <= 1).
  { apply (at_most_one_image (run tr) _ y). intros x Hx. unfold fibre in Hx.
    apply filter_In in Hx as [_ Hx]. destruct (eq_dec y (run tr x)); [auto | discriminate]. }
  assert (2 ^ total tr * length (run_image tr (fibre tr D y)) <= 2 ^ total tr * 1)
    by (apply Nat.mul_le_mono_l; exact Hle).
  lia.
Qed.

(** * Sums and halvings *)

Local Open Scope R_scope.

Definition rsum (g : St -> R) (l : list St) : R := fold_right (fun x acc => g x + acc) 0 l.

Lemma rsum_ext : forall f g l, (forall x, In x l -> f x = g x) -> rsum f l = rsum g l.
Proof.
  intros f g l. induction l as [| a l IH]; intro H; simpl; [reflexivity |].
  rewrite (H a (or_introl eq_refl)), (IH (fun x Hx => H x (or_intror Hx))). reflexivity.
Qed.

Lemma rsum_le : forall f g l, (forall x, In x l -> f x <= g x) -> rsum f l <= rsum g l.
Proof.
  intros f g l. induction l as [| a l IH]; intro H; simpl; [lra |].
  apply Rplus_le_compat; [apply H; left; reflexivity | apply IH; intros x Hx; apply H; right; exact Hx].
Qed.

Lemma rsum_plus : forall f g l, rsum (fun x => f x + g x) l = rsum f l + rsum g l.
Proof. intros f g l. induction l as [| a l IH]; simpl; [lra | rewrite IH; lra]. Qed.

Lemma rsum_opp : forall f l, rsum (fun x => - f x) l = - rsum f l.
Proof. intros f l. induction l as [| a l IH]; simpl; [lra | rewrite IH; lra]. Qed.

Lemma rsum_scal_l : forall c f l, rsum (fun x => c * f x) l = c * rsum f l.
Proof. intros c f l. induction l as [| a l IH]; simpl; [lra | rewrite IH; lra]. Qed.

Lemma rsum_scal_r : forall c f l, rsum (fun x => f x * c) l = rsum f l * c.
Proof. intros c f l. induction l as [| a l IH]; simpl; [lra | rewrite IH; lra]. Qed.

Lemma rsum_zero : forall l, rsum (fun _ => 0) l = 0.
Proof. intro l. induction l as [| a l IH]; simpl; [reflexivity | rewrite IH; lra]. Qed.

Lemma rsum_nonneg : forall f l, (forall x, In x l -> 0 <= f x) -> 0 <= rsum f l.
Proof.
  intros f l. induction l as [| a l IH]; intro H; simpl; [lra |].
  apply Rplus_le_le_0_compat; [apply H; left; reflexivity | apply IH; intros x Hx; apply H; right; exact Hx].
Qed.

Lemma rsum_ge_elt : forall f l x, (forall y, In y l -> 0 <= f y) -> In x l -> f x <= rsum f l.
Proof.
  intros f l. induction l as [| a l IH]; intros x H Hx; [destruct Hx |]. simpl.
  destruct Hx as [<- | Hx].
  - assert (0 <= rsum f l) by (apply rsum_nonneg; intros y Hy; apply H; right; exact Hy). lra.
  - assert (0 <= f a) by (apply H; left; reflexivity).
    assert (f x <= rsum f l) by (apply IH; [intros y Hy; apply H; right; exact Hy | exact Hx]). lra.
Qed.

Lemma rsum_swap : forall (g : St -> St -> R) l1 l2,
  rsum (fun x => rsum (fun y => g x y) l2) l1 = rsum (fun y => rsum (fun x => g x y) l1) l2.
Proof.
  intros g l1 l2. induction l1 as [| a l1 IH]; simpl.
  - symmetry. apply rsum_zero.
  - rewrite IH, <- rsum_plus. reflexivity.
Qed.

Lemma rsum_cons : forall g x l, rsum g (x :: l) = g x + rsum g l.
Proof. reflexivity. Qed.

Lemma rsum_count : forall (P : St -> bool) c l,
  rsum (fun x => if P x then c else 0) l = c * INR (length (filter P l)).
Proof.
  intros P c l. induction l as [| a l IH]; [unfold rsum; simpl; lra |].
  rewrite rsum_cons, IH. cbn [filter]. destruct (P a); cbn [length]; [rewrite S_INR |]; ring.
Qed.

Lemma rsum_single : forall (g : St -> R) l x, NoDup l -> In x l ->
  rsum (fun y => if eq_dec y x then g y else 0) l = g x.
Proof.
  intros g l x. induction l as [| a l IH]; intros Hnd Hx; [destruct Hx |].
  inversion Hnd as [| ? ? Hnotin Hl]; subst. simpl.
  destruct (eq_dec a x) as [<- | Hne].
  - assert (rsum (fun y => if eq_dec y a then g y else 0) l = 0).
    { transitivity (rsum (fun _ => 0) l); [| apply rsum_zero]. apply rsum_ext. intros y Hy.
      destruct (eq_dec y a) as [-> | _]; [contradiction | reflexivity]. }
    lra.
  - destruct Hx as [-> | Hx]; [contradiction |]. rewrite (IH Hl Hx). lra.
Qed.

Lemma rsum_count_once : forall (z : St) (c : R) l, NoDup l -> In z l ->
  rsum (fun y => if eq_dec z y then c else 0) l = c.
Proof.
  intros z c l Hnd Hz.
  transitivity (rsum (fun y => if eq_dec y z then (fun _ : St => c) y else 0) l).
  - apply rsum_ext. intros y _.
    destruct (eq_dec z y) as [E1 | E1]; destruct (eq_dec y z) as [E2 | E2]; congruence.
  - apply (rsum_single (fun _ => c) l z Hnd Hz).
Qed.

(** Halvings: logarithms to base two. *)
Definition lg (x : R) : R := ln x / ln 2.

Lemma ln2_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Lemma ln_quot : forall x y, 0 < x -> 0 < y -> ln (x / y) = ln x - ln y.
Proof.
  intros x y Hx Hy. unfold Rdiv. rewrite ln_mult by (try apply Rinv_0_lt_compat; assumption).
  rewrite ln_Rinv by exact Hy. lra.
Qed.

Lemma ln_le_sub : forall y, 0 < y -> ln y <= y - 1.
Proof. intros y Hy. pose proof (exp_ineq1_le (ln y)) as H. rewrite exp_ln in H by exact Hy. lra. Qed.

Lemma ln_mono : forall x y, 0 < x -> x <= y -> ln x <= ln y.
Proof.
  intros x y Hx Hxy. destruct (Rle_lt_or_eq_dec x y Hxy) as [H | H].
  - left. apply ln_increasing; assumption.
  - subst. lra.
Qed.

Lemma ln_two_to_the : forall c, ln (INR (2 ^ c)) = INR c * ln 2.
Proof.
  intro c. rewrite pow_INR. replace (INR 2) with 2 by (simpl; lra). apply ln_pow. lra.
Qed.

(** One term of Gibbs' inequality. *)
Lemma gibbs_term : forall w W n, 0 <= w -> w <= W -> 1 <= n ->
  w * ln (W / w) <= W / n - w + w * ln n.
Proof.
  intros w W n Hw HwW Hn.
  destruct (Rle_lt_or_eq_dec 0 w Hw) as [Hwpos | Hw0].
  - assert (HW : 0 < W) by lra.
    set (q := W / (n * w)).
    assert (Hq : 0 < q) by (unfold q; apply Rdiv_lt_0_compat; [exact HW | apply Rmult_lt_0_compat; lra]).
    assert (Heq : W / w = n * q) by (unfold q; field; lra).
    rewrite Heq, ln_mult by lra.
    pose proof (ln_le_sub q Hq) as Hl.
    assert (Hwq : w * q = W / n) by (unfold q; field; lra).
    assert (w * (ln n + ln q) <= w * ln n + w * (q - 1)) by nra.
    assert (w * (q - 1) = W / n - w) by (rewrite Rmult_minus_distr_l, Hwq; lra).
    lra.
  - subst w. rewrite !Rmult_0_l.
    assert (0 <= W / n) by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
    lra.
Qed.

(** * The certainty count *)

Section Count.

Variable tr : list I.
Variable D : list St.
Variable p : St -> R.

(** A few starts it could have been, each with its chance. *)
Definition chances_on_the_starts : Prop :=
  NoDup D /\ (forall x, In x D -> 0 <= p x) /\ rsum p D = 1.

(** The chance that the reading f reads what it reads at x. *)
Definition chance {B : Type} (dec : forall a b : B, {a = b} + {a <> b}) (f : St -> B) (x : St) : R :=
  rsum (fun x' => if dec (f x') (f x) then p x' else 0) D.

Definition ends_alike (x : St) : R := chance eq_dec (run tr) x.

Definition not_known : R := rsum (fun x => - (p x * lg (p x))) D.

Definition destroyed : R := rsum (fun x => p x * lg (ends_alike x / p x)) D.

Definition still_held : R := rsum (fun x => - (p x * lg (ends_alike x))) D.

Lemma chance_nonneg : forall B dec (f : St -> B) x,
  (forall x, In x D -> 0 <= p x) -> 0 <= chance dec f x.
Proof.
  intros B dec f x Hp. apply rsum_nonneg. intros y Hy. destruct (dec (f y) (f x)); [apply Hp, Hy | lra].
Qed.

Lemma chance_ge : forall B dec (f : St -> B) x,
  (forall x, In x D -> 0 <= p x) -> In x D -> p x <= chance dec f x.
Proof.
  intros B dec f x Hp Hx. unfold chance.
  replace (p x) with (if dec (f x) (f x) then p x else 0) at 1 by (destruct (dec (f x) (f x)); congruence).
  apply (rsum_ge_elt (fun x' => if dec (f x') (f x) then p x' else 0)); [| exact Hx].
  intros y Hy. destruct (dec (f y) (f x)); [apply Hp, Hy | lra].
Qed.

Lemma chance_le_one : forall B dec (f : St -> B) x,
  chances_on_the_starts -> chance dec f x <= 1.
Proof.
  intros B dec f x [_ [Hp H1]]. rewrite <- H1. apply rsum_le. intros y Hy.
  destruct (dec (f y) (f x)); [lra | apply Hp, Hy].
Qed.

(** Where p is zero a term is zero; where it isn't, every chance of a
    reading at x is positive. *)
Lemma zero_or_positive : forall x, In x D -> (forall x, In x D -> 0 <= p x) ->
  p x = 0 \/ (0 < p x /\ forall B dec (f : St -> B), 0 < chance dec f x).
Proof.
  intros x Hx Hp. destruct (Rle_lt_or_eq_dec 0 (p x) (Hp x Hx)) as [Hpos | H0]; [right | left; auto].
  split; [exact Hpos |]. intros B dec f. pose proof (chance_ge B dec f x Hp Hx). lra.
Qed.

Theorem the_split : chances_on_the_starts -> not_known = destroyed + still_held.
Proof.
  intros [Hnd [Hp H1]]. unfold not_known, destroyed, still_held. rewrite <- rsum_plus.
  apply rsum_ext. intros x Hx. unfold lg.
  destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hc]].
  - rewrite H0. lra.
  - pose proof (Hc St eq_dec (run tr)) as He. fold (ends_alike x) in He.
    rewrite ln_quot by assumption. pose proof ln2_pos. field. lra.
Qed.

Theorem both_parts_are_not_negative : chances_on_the_starts -> 0 <= destroyed /\ 0 <= still_held.
Proof.
  intros Hc. destruct Hc as [Hnd [Hp H1]] eqn:Ec. pose proof ln2_pos. split.
  - apply rsum_nonneg. intros x Hx. unfold lg.
    destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hch]]; [rewrite H0; lra |].
    pose proof (chance_ge St eq_dec (run tr) x Hp Hx) as Hge. fold (ends_alike x) in Hge.
    assert (0 <= ln (ends_alike x / p x)).
    { rewrite <- ln_1. apply ln_mono; [lra |]. apply (Rmult_le_reg_r (p x)); [exact Hpos |].
      field_simplify; lra. }
    apply Rmult_le_pos; [lra |]. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - apply rsum_nonneg. intros x Hx. unfold lg.
    destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hch]]; [rewrite H0; lra |].
    pose proof (Hch St eq_dec (run tr)) as He. fold (ends_alike x) in He.
    pose proof (chance_le_one St eq_dec (run tr) x Hc) as Hle. fold (ends_alike x) in Hle.
    assert (ln (ends_alike x) <= 0) by (rewrite <- ln_1; apply ln_mono; lra).
    assert (ln (ends_alike x) / ln 2 <= 0).
    { unfold Rdiv. assert (0 < / ln 2) by (apply Rinv_0_lt_compat; lra). nra. }
    nra.
Qed.

Theorem the_price_covered_what_was_destroyed :
  halving_rule -> chances_on_the_starts -> destroyed <= INR (total tr).
Proof.
  intros Hh Hc. destruct Hc as [Hnd [Hp H1]] eqn:Ec.
  set (N := INR (2 ^ total tr)).
  assert (HN : 1 <= N).
  { unfold N. replace 1 with (INR 1) by reflexivity. apply le_INR.
    pose proof (Nat.pow_nonzero 2 (total tr)). lia. }
  (* the chances of ending alike add up to at most N *)
  assert (Hsum : rsum ends_alike D <= N).
  { unfold ends_alike, chance.
    rewrite (rsum_swap (fun x x' => if eq_dec (run tr x') (run tr x) then p x' else 0) D D).
    apply Rle_trans with (rsum (fun x' => p x' * N) D).
    - apply rsum_le. intros x' Hx'.
      assert (Hcnt : rsum (fun x => if eq_dec (run tr x') (run tr x) then p x' else 0) D
                     = p x' * INR (length (fibre tr D (run tr x')))).
      { unfold fibre. rewrite <- rsum_count. apply rsum_ext. intros x _.
        destruct (eq_dec (run tr x') (run tr x)); reflexivity. }
      rewrite Hcnt. apply Rmult_le_compat_l; [apply Hp, Hx' |]. unfold N. apply le_INR.
      apply fibre_bound; assumption.
    - rewrite rsum_scal_r, H1. lra. }
  (* Gibbs' inequality, term by term *)
  assert (Hnat : rsum (fun x => p x * ln (ends_alike x / p x)) D <= ln N).
  { apply Rle_trans with (rsum (fun x => ends_alike x / N - p x + p x * ln N) D).
    - apply rsum_le. intros x Hx. apply gibbs_term; [apply Hp, Hx | | exact HN].
      apply chance_ge; assumption.
    - rewrite !rsum_plus. unfold Rminus. rewrite rsum_plus, rsum_opp, rsum_scal_r, H1.
      unfold Rdiv. rewrite rsum_scal_r.
      assert (rsum ends_alike D * / N <= 1).
      { apply (Rmult_le_reg_r N); [lra |]. rewrite Rmult_assoc, Rinv_l by lra. lra. }
      lra. }
  unfold destroyed, lg.
  assert (Hb : rsum (fun x => p x * (ln (ends_alike x / p x) / ln 2)) D
               = rsum (fun x => p x * ln (ends_alike x / p x)) D * / ln 2).
  { rewrite <- rsum_scal_r. apply rsum_ext. intros x _. unfold Rdiv. ring. }
  rewrite Hb. unfold N in Hnat. rewrite ln_two_to_the in Hnat.
  pose proof ln2_pos.
  apply (Rmult_le_reg_r (ln 2)); [lra |]. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

(** The same numbers, summed over end states as the Python check does. *)
Definition lands_on (y : St) : R := rsum (fun x => if eq_dec (run tr x) y then p x else 0) D.

Lemma by_end_states : forall g : St -> R,
  rsum (fun y => rsum (fun x => if eq_dec (run tr x) y then g x else 0) D) (run_image tr D) = rsum g D.
Proof.
  intro g. rewrite (rsum_swap (fun y x => if eq_dec (run tr x) y then g x else 0)).
  apply rsum_ext. intros x Hx. apply rsum_count_once; [apply NoDup_nodup |].
  apply run_image_spec. exists x. split; [exact Hx | reflexivity].
Qed.

Theorem the_count_by_end_states :
  destroyed = rsum (fun y => rsum (fun x => if eq_dec (run tr x) y
                                            then p x * lg (lands_on y / p x) else 0) D) (run_image tr D) /\
  still_held = rsum (fun y => - (lands_on y * lg (lands_on y))) (run_image tr D).
Proof.
  split.
  - unfold destroyed. rewrite <- by_end_states. apply rsum_ext. intros y _. apply rsum_ext. intros x _.
    destruct (eq_dec (run tr x) y) as [<- | _]; reflexivity.
  - unfold still_held. rewrite <- by_end_states. apply rsum_ext. intros y _.
    transitivity (rsum (fun x => (if eq_dec (run tr x) y then p x else 0) * (- lg (lands_on y))) D).
    + apply rsum_ext. intros x _. destruct (eq_dec (run tr x) y) as [<- | _]; [| ring].
      unfold ends_alike, chance, lands_on. ring.
    + rewrite rsum_scal_r. fold (lands_on y). ring.
Qed.

(** * The watcher *)

Variables (O : Type) (obs : St -> O).
Variable O_dec : forall a b : O, {a = b} + {a <> b}.

Fixpoint states_along (s : St) (t : list I) : list St :=
  match t with
  | [] => [s]
  | i :: rest => s :: states_along (step s i) rest
  end.

(** Only equality of two observations matters when forming the piles. *)
Definition view (x : St) : O := obs x.
Definition view_dec : forall a b : O, {a = b} + {a <> b} := O_dec.
Definition pair_dec : forall a b : O * St, {a = b} + {a <> b}.
Proof.
  intros [v1 e1] [v2 e2].
  destruct (view_dec v1 v2) as [Hv | Hv]; destruct (eq_dec e1 e2) as [He | He];
    [left; congruence | right; congruence | right; congruence | right; congruence].
Defined.

Definition sees_alike (x : St) : R := chance view_dec view x.

Definition sees_and_ends_alike (x : St) : R := chance pair_dec (fun x => (view x, run tr x)) x.

Definition left_to_the_watcher : R := rsum (fun x => p x * lg (sees_alike x / p x)) D.

Definition learned : R := not_known - left_to_the_watcher.

Definition learned_and_held : R :=
  rsum (fun x => p x * lg (sees_and_ends_alike x / (sees_alike x * ends_alike x))) D.

Definition learned_and_gone : R :=
  rsum (fun x => p x * lg (ends_alike x / sees_and_ends_alike x)) D.

Theorem what_the_watcher_learned_is_a_fact_about_the_start :
  chances_on_the_starts -> learned = rsum (fun x => - (p x * lg (sees_alike x))) D.
Proof.
  intros [Hnd [Hp H1]]. unfold learned, not_known, left_to_the_watcher.
  unfold Rminus. rewrite <- rsum_opp, <- rsum_plus. apply rsum_ext. intros x Hx. unfold lg.
  destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hc]]; [rewrite H0; lra |].
  pose proof (Hc _ view_dec view) as Hv. fold (sees_alike x) in Hv.
  rewrite ln_quot by assumption. pose proof ln2_pos. field. lra.
Qed.

Lemma joint_le_end : forall x, (forall x, In x D -> 0 <= p x) -> sees_and_ends_alike x <= ends_alike x.
Proof.
  intros x Hp. unfold sees_and_ends_alike, ends_alike, chance. apply rsum_le. intros y Hy.
  destruct (pair_dec (view y, run tr y) (view x, run tr x)) as [He | He].
  - injection He as _ He. destruct (eq_dec (run tr y) (run tr x)); [lra | contradiction].
  - destruct (eq_dec (run tr y) (run tr x)); [apply Hp, Hy | lra].
Qed.

Theorem the_watcher_s_split :
  chances_on_the_starts -> learned = learned_and_held + learned_and_gone.
Proof.
  intros Hc. rewrite (what_the_watcher_learned_is_a_fact_about_the_start Hc).
  destruct Hc as [Hnd [Hp H1]]. unfold learned_and_held, learned_and_gone. rewrite <- rsum_plus.
  apply rsum_ext. intros x Hx. unfold lg.
  destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hc]]; [rewrite H0; lra |].
  pose proof (Hc _ view_dec view) as Hv. fold (sees_alike x) in Hv.
  pose proof (Hc _ eq_dec (run tr)) as He. fold (ends_alike x) in He.
  pose proof (Hc _ pair_dec (fun x => (view x, run tr x))) as Hj. fold (sees_and_ends_alike x) in Hj.
  rewrite !ln_quot by (try apply Rmult_lt_0_compat; assumption).
  rewrite ln_mult by assumption. pose proof ln2_pos. field. lra.
Qed.

Theorem what_is_gone_was_destroyed :
  chances_on_the_starts -> 0 <= learned_and_gone /\ learned_and_gone <= destroyed.
Proof.
  intros [Hnd [Hp H1]]. pose proof ln2_pos. split.
  - apply rsum_nonneg. intros x Hx. unfold lg.
    destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hc]]; [rewrite H0; lra |].
    pose proof (Hc _ pair_dec (fun x => (view x, run tr x))) as Hj. fold (sees_and_ends_alike x) in Hj.
    pose proof (joint_le_end x Hp) as Hle.
    assert (0 <= ln (ends_alike x / sees_and_ends_alike x)).
    { rewrite <- ln_1. apply ln_mono; [lra |]. apply (Rmult_le_reg_r (sees_and_ends_alike x)); [lra |].
      field_simplify; lra. }
    apply Rmult_le_pos; [lra |]. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - unfold destroyed. apply rsum_le. intros x Hx. unfold lg.
    destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hc]]; [rewrite H0; lra |].
    pose proof (Hc _ pair_dec (fun x => (view x, run tr x))) as Hj. fold (sees_and_ends_alike x) in Hj.
    pose proof (Hc _ eq_dec (run tr)) as He. fold (ends_alike x) in He.
    pose proof (chance_ge _ pair_dec (fun x => (view x, run tr x)) x Hp Hx) as Hge.
    fold (sees_and_ends_alike x) in Hge.
    assert (Hln : ln (ends_alike x / sees_and_ends_alike x) <= ln (ends_alike x / p x)).
    { apply ln_mono; [apply Rdiv_lt_0_compat; lra |].
      unfold Rdiv. apply Rmult_le_compat_l; [lra |]. apply Rinv_le_contravar; lra. }
    apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra |].
    exact Hln.
Qed.

Theorem what_is_gone_was_paid_for :
  halving_rule -> chances_on_the_starts -> learned_and_gone <= INR (total tr).
Proof.
  intros Hh Hc. pose proof (what_is_gone_was_destroyed Hc) as [_ H].
  pose proof (the_price_covered_what_was_destroyed Hh Hc). lra.
Qed.

(** In the sum of p x times (sees_alike x times ends_alike x over
    sees_and_ends_alike x), the starts of one cell of what is seen and
    where it ends add up to at most one. *)
Lemma one_cell : forall a b, (forall x, In x D -> 0 <= p x) ->
  rsum (fun x => if view_dec (view a) (view x)
                 then if eq_dec (run tr b) (run tr x) then p x / sees_and_ends_alike x else 0
                 else 0) D <= 1.
Proof.
  intros a b Hp.
  set (m := rsum (fun x => if pair_dec (view x, run tr x) (view a, run tr b) then p x else 0) D).
  assert (Hm : 0 <= m) by (apply rsum_nonneg; intros y Hy; destruct (pair_dec _ _); [apply Hp, Hy | lra]).
  assert (Heq : rsum (fun x => if view_dec (view a) (view x)
                     then if eq_dec (run tr b) (run tr x) then p x / sees_and_ends_alike x else 0
                     else 0) D
                = m * / m).
  { unfold m at 1. rewrite <- rsum_scal_r. apply rsum_ext. intros x _.
    destruct (view_dec (view a) (view x)) as [Hv | Hv];
      [destruct (eq_dec (run tr b) (run tr x)) as [He | He] |].
    - assert (Hjx : sees_and_ends_alike x = m).
      { unfold sees_and_ends_alike, chance, m. rewrite <- Hv, <- He. reflexivity. }
      rewrite Hjx. destruct (pair_dec (view x, run tr x) (view a, run tr b)) as [_ | Hn];
        [unfold Rdiv; reflexivity | exfalso; apply Hn; rewrite Hv, He; reflexivity].
    - destruct (pair_dec (view x, run tr x) (view a, run tr b)) as [Hpair | _]; [| ring].
      injection Hpair as _ Hpair. congruence.
    - destruct (pair_dec (view x, run tr x) (view a, run tr b)) as [Hpair | _]; [| ring].
      injection Hpair as Hpair _. congruence. }
  rewrite Heq. destruct (Rle_lt_or_eq_dec 0 m Hm) as [Hpos | H0].
  - rewrite Rinv_r by lra. lra.
  - rewrite <- H0, Rmult_0_l. lra.
Qed.

Theorem the_part_still_held_is_not_negative : chances_on_the_starts -> 0 <= learned_and_held.
Proof.
  intros Hc. destruct Hc as [Hnd [Hp H1]] eqn:Ec. pose proof ln2_pos.
  set (T := rsum (fun x => p x * (sees_alike x * ends_alike x / sees_and_ends_alike x)) D).
  (* term by term, ln y is at least 1 - 1/y *)
  assert (Hterm : rsum (fun x => p x - p x * (sees_alike x * ends_alike x / sees_and_ends_alike x)) D
                  <= rsum (fun x => p x * ln (sees_and_ends_alike x / (sees_alike x * ends_alike x))) D).
  { apply rsum_le. intros x Hx.
    destruct (zero_or_positive x Hx Hp) as [H0 | [Hpos Hch]]; [rewrite H0; lra |].
    pose proof (Hch _ view_dec view) as Hv. fold (sees_alike x) in Hv.
    pose proof (Hch _ eq_dec (run tr)) as He. fold (ends_alike x) in He.
    pose proof (Hch _ pair_dec (fun x => (view x, run tr x))) as Hj. fold (sees_and_ends_alike x) in Hj.
    set (y := sees_alike x * ends_alike x / sees_and_ends_alike x).
    assert (Hy : 0 < y) by (unfold y; apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat |]; lra).
    assert (Hinv : sees_and_ends_alike x / (sees_alike x * ends_alike x) = / y)
      by (unfold y; field; split; lra).
    rewrite Hinv, ln_Rinv by exact Hy. pose proof (ln_le_sub y Hy). nra. }
  (* the starts add up, cell by cell, to at most one *)
  assert (HT : T <= 1).
  { assert (Hprod : forall x, p x * (sees_alike x * ends_alike x / sees_and_ends_alike x)
              = rsum (fun a => rsum (fun b =>
                  p x / sees_and_ends_alike x *
                  ((if view_dec (view a) (view x) then p a else 0) *
                   (if eq_dec (run tr b) (run tr x) then p b else 0))) D) D).
    { intro x. symmetry.
      transitivity (rsum (fun a => (p x / sees_and_ends_alike x *
                                    (if view_dec (view a) (view x) then p a else 0)) *
                                   rsum (fun b => if eq_dec (run tr b) (run tr x) then p b else 0) D) D).
      { apply rsum_ext. intros a _. rewrite <- rsum_scal_l. apply rsum_ext. intros b _. ring. }
      rewrite rsum_scal_r, rsum_scal_l.
      unfold sees_alike, ends_alike, chance. unfold Rdiv. ring. }
    unfold T. rewrite (rsum_ext _ _ D (fun x _ => Hprod x)).
    rewrite (rsum_swap (fun x a => rsum (fun b =>
               p x / sees_and_ends_alike x *
               ((if view_dec (view a) (view x) then p a else 0) *
                (if eq_dec (run tr b) (run tr x) then p b else 0))) D)).
    apply Rle_trans with (rsum (fun a => rsum (fun b => p a * p b) D) D).
    - apply rsum_le. intros a Ha.
      rewrite (rsum_swap (fun x b =>
                 p x / sees_and_ends_alike x *
                 ((if view_dec (view a) (view x) then p a else 0) *
                  (if eq_dec (run tr b) (run tr x) then p b else 0)))).
      apply rsum_le. intros b Hb.
      apply Rle_trans with (p a * p b * rsum (fun x => if view_dec (view a) (view x)
                     then if eq_dec (run tr b) (run tr x) then p x / sees_and_ends_alike x else 0
                     else 0) D).
      + right. rewrite <- rsum_scal_l. apply rsum_ext. intros x _.
        destruct (view_dec (view a) (view x)); destruct (eq_dec (run tr b) (run tr x)); ring.
      + pose proof (one_cell a b Hp) as Hcell.
        assert (0 <= p a * p b) by (apply Rmult_le_pos; [apply Hp, Ha | apply Hp, Hb]). nra.
    - apply Rle_trans with (rsum (fun a => p a * 1) D).
      + right. apply rsum_ext. intros a _. rewrite rsum_scal_l, H1. reflexivity.
      + rewrite rsum_scal_r, H1. lra. }
  assert (Hdiff : rsum (fun x => p x - p x * (sees_alike x * ends_alike x / sees_and_ends_alike x)) D
                  = 1 - T).
  { unfold Rminus. rewrite rsum_plus, rsum_opp, H1. reflexivity. }
  unfold learned_and_held, lg.
  assert (Hb : rsum (fun x => p x * (ln (sees_and_ends_alike x / (sees_alike x * ends_alike x)) / ln 2)) D
               = rsum (fun x => p x * ln (sees_and_ends_alike x / (sees_alike x * ends_alike x))) D * / ln 2).
  { rewrite <- rsum_scal_r. apply rsum_ext. intros x _. unfold Rdiv. ring. }
  rewrite Hb. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
Qed.

(** * A run that costs nothing *)

Theorem a_free_run_keeps_what_the_watcher_saw :
  halving_rule -> total tr = 0%nat -> forall x x', run tr x = run tr x' -> view x = view x'.
Proof.
  intros Hh H0 x x' Hrun. destruct (eq_dec x x') as [<- | Hne]; [reflexivity |].
  pose proof (a_merge_costs_the_run Hh tr x x' Hne Hrun). lia.
Qed.

Lemma a_free_run_ends_alike_only_with_itself :
  halving_rule -> total tr = 0%nat -> chances_on_the_starts ->
  forall x, In x D -> ends_alike x = p x /\ sees_and_ends_alike x = p x.
Proof.
  intros Hh H0 Hc x Hx. destruct Hc as [Hnd [Hp H1]] eqn:Ec.
  assert (He : ends_alike x = p x).
  { unfold ends_alike, chance. rewrite <- (rsum_single p D x Hnd Hx). apply rsum_ext. intros y _.
    destruct (eq_dec (run tr y) (run tr x)) as [E | E]; destruct (eq_dec y x) as [<- | N]; try reflexivity.
    - pose proof (a_merge_costs_the_run Hh tr y x N E). lia.
    - congruence. }
  split; [exact He |].
  pose proof (chance_ge _ pair_dec (fun x => (view x, run tr x)) x Hp Hx) as Hge.
  pose proof (joint_le_end x Hp) as Hle. fold (sees_and_ends_alike x) in Hge. lra.
Qed.

Theorem a_free_run_keeps_everything_the_watcher_learned :
  halving_rule -> total tr = 0%nat -> chances_on_the_starts ->
  learned_and_gone = 0 /\ destroyed = 0 /\ learned_and_held = learned.
Proof.
  intros Hh H0 Hc.
  assert (Hgone : learned_and_gone = 0).
  { unfold learned_and_gone. transitivity (rsum (fun _ => 0) D); [| apply rsum_zero]. apply rsum_ext. intros x Hx.
    destruct (a_free_run_ends_alike_only_with_itself Hh H0 Hc x Hx) as [He Hj].
    rewrite He, Hj. destruct Hc as [_ [Hp _]].
    destruct (zero_or_positive x Hx Hp) as [Hz | [Hpos _]]; [rewrite Hz; ring |].
    unfold Rdiv. rewrite Rinv_r by lra. unfold lg. rewrite ln_1. unfold Rdiv. ring. }
  split; [exact Hgone |]. split.
  - unfold destroyed. transitivity (rsum (fun _ => 0) D); [| apply rsum_zero]. apply rsum_ext. intros x Hx.
    destruct (a_free_run_ends_alike_only_with_itself Hh H0 Hc x Hx) as [He _].
    rewrite He. destruct Hc as [_ [Hp _]].
    destruct (zero_or_positive x Hx Hp) as [Hz | [Hpos _]]; [rewrite Hz; ring |].
    unfold Rdiv. rewrite Rinv_r by lra. unfold lg. rewrite ln_1. unfold Rdiv. ring.
  - rewrite (the_watcher_s_split Hc), Hgone. ring.
Qed.

Theorem watcher_bound : chances_on_the_starts ->
    learned <= learned_and_held + destroyed /\
    (halving_rule -> total tr = 0%nat -> learned = learned_and_held).
Proof.
  intro P. split.
  - pose proof (what_is_gone_was_destroyed P).
    rewrite (the_watcher_s_split P). lra.
  - intros H Z. symmetry.
    exact (proj2 (proj2 (a_free_run_keeps_everything_the_watcher_learned H Z P))).
Qed.
End Count.

End Machine.

Arguments halving_rule {St I} step price eq_dec.
Arguments total {I} price tr.
Arguments rsum {St} g l.
Arguments chances_on_the_starts {St} D p.
Arguments chance {St} D p {B} dec f x.
Arguments ends_alike {St I} step eq_dec tr D p x.
Arguments destroyed {St I} step eq_dec tr D p.
Arguments sees_alike {St} D p {O} obs O_dec x.
Arguments learned {St} D p {O} obs O_dec.
Arguments learned_and_held {St I} step eq_dec tr D p {O} obs O_dec.
Arguments learned_and_gone {St I} step eq_dec tr D p {O} obs O_dec.
Arguments what_the_watcher_learned_is_a_fact_about_the_start {St} D p {O} obs O_dec _.
Arguments a_free_run_keeps_everything_the_watcher_learned {St I} step price eq_dec tr D p {O} obs O_dec _ _ _.

(** * The demon on a sheet of paper *)

(** A hidden bit and a display.  MEASURE adds the hidden bit into the
    display the way a light switch adds. *)
Inductive demon_move : Type := measure.

Definition demon_step (s : bool * bool) (_ : demon_move) : bool * bool := (fst s, xorb (snd s) (fst s)).

(* SAFE: MEASURE makes no two arrows meet, so the halving rule lets it cost nothing; this is the free look. *)
Definition demon_price (_ : demon_move) : nat := 0.

Definition demon_dec : forall a b : bool * bool, {a = b} + {a <> b}.
Proof. decide equality; apply bool_dec. Defined.

Lemma demon_step_injective : forall a b, demon_step a measure = demon_step b measure -> a = b.
Proof. intros [h1 d1] [h2 d2] H. unfold demon_step in H. simpl in H. injection H as Hh Hd. subst h2.
  destruct h1, d1, d2; simpl in Hd; congruence.
Qed.

Lemma map_injective_nodup : forall (f : bool * bool -> bool * bool) l,
  (forall a b, f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
Proof.
  intros f l Hf. induction l as [| x l IH]; intro Hnd; simpl; [constructor |].
  inversion Hnd as [| ? ? Hnotin Hl]; subst. constructor; [| apply IH, Hl].
  intro Hin. apply in_map_iff in Hin as [y [Hy Hyl]]. apply Hf in Hy. subst y. contradiction.
Qed.

Lemma demon_halving_rule : halving_rule demon_step demon_price demon_dec.
Proof.
  intros [] D HD. unfold image_size.
  rewrite nodup_fixed_point by (apply map_injective_nodup; [apply demon_step_injective | exact HD]).
  rewrite map_length. unfold demon_price. simpl. lia.
Qed.

Definition blank_display : list (bool * bool) := [(false, false); (true, false)].

Local Open Scope R_scope.

Definition half (_ : bool * bool) : R := / 2.

Lemma lg_half : lg (/ 2) = -1.
Proof. unfold lg. rewrite ln_Rinv by lra. pose proof ln2_pos. field. lra. Qed.

Definition photographs (s : bool * bool) :=
  map snd (@states_along _ _ demon_step s [measure]).
Theorem the_demon_s_watcher_learns_one_bit_and_the_machine_keeps_it :
  total demon_price [measure] = 0%nat /\
  learned blank_display half photographs (list_eq_dec bool_dec) = 1 /\
  learned_and_held demon_step demon_dec [measure] blank_display half photographs (list_eq_dec bool_dec) = 1 /\
  learned_and_gone demon_step demon_dec [measure] blank_display half photographs (list_eq_dec bool_dec) = 0.
Proof.
  assert (Hc : chances_on_the_starts blank_display half).
  { split; [| split].
    - constructor; [simpl; intros [H | []]; discriminate | constructor; [simpl; tauto | constructor]].
    - intros x _. unfold half. lra.
    - unfold rsum, half. simpl. lra. }
  assert (Hlearned : learned blank_display half photographs (list_eq_dec bool_dec) = 1).
  { rewrite what_the_watcher_learned_is_a_fact_about_the_start by exact Hc.
    unfold rsum, sees_alike, chance, view, half. simpl.
    rewrite ?Rplus_0_r, ?Rplus_0_l, lg_half. lra. }
  destruct (a_free_run_keeps_everything_the_watcher_learned demon_step demon_price demon_dec
              [measure] blank_display half photographs (list_eq_dec bool_dec) demon_halving_rule eq_refl Hc)
    as [Hgone [_ Hheld]].
  split; [reflexivity |]. split; [exact Hlearned |]. split; [rewrite Hheld; exact Hlearned | exact Hgone].
Qed.

Print Assumptions total_app.
Print Assumptions run_app.
Print Assumptions run_image_spec.
Print Assumptions run_image_step.
Print Assumptions the_halving_rule_along_a_run.
Print Assumptions at_most_one_image.
Print Assumptions a_merge_is_paid.
Print Assumptions two_starts_that_land_together_met_at_a_paid_step.
Print Assumptions a_merge_costs_the_run.
Print Assumptions fibre_bound.
Print Assumptions rsum_ext.
Print Assumptions rsum_le.
Print Assumptions rsum_plus.
Print Assumptions rsum_opp.
Print Assumptions rsum_scal_l.
Print Assumptions rsum_scal_r.
Print Assumptions rsum_zero.
Print Assumptions rsum_nonneg.
Print Assumptions rsum_ge_elt.
Print Assumptions rsum_swap.
Print Assumptions rsum_cons.
Print Assumptions rsum_count.
Print Assumptions rsum_single.
Print Assumptions rsum_count_once.
Print Assumptions ln2_pos.
Print Assumptions ln_quot.
Print Assumptions ln_le_sub.
Print Assumptions ln_mono.
Print Assumptions ln_two_to_the.
Print Assumptions gibbs_term.
Print Assumptions chance_nonneg.
Print Assumptions chance_ge.
Print Assumptions chance_le_one.
Print Assumptions zero_or_positive.
Print Assumptions the_split.
Print Assumptions both_parts_are_not_negative.
Print Assumptions the_price_covered_what_was_destroyed.
Print Assumptions by_end_states.
Print Assumptions the_count_by_end_states.
Print Assumptions what_the_watcher_learned_is_a_fact_about_the_start.
Print Assumptions joint_le_end.
Print Assumptions the_watcher_s_split.
Print Assumptions what_is_gone_was_destroyed.
Print Assumptions what_is_gone_was_paid_for.
Print Assumptions one_cell.
Print Assumptions the_part_still_held_is_not_negative.
Print Assumptions a_free_run_keeps_what_the_watcher_saw.
Print Assumptions a_free_run_ends_alike_only_with_itself.
Print Assumptions a_free_run_keeps_everything_the_watcher_learned.
Print Assumptions demon_step_injective.
Print Assumptions map_injective_nodup.
Print Assumptions demon_halving_rule.
Print Assumptions lg_half.
Print Assumptions the_demon_s_watcher_learns_one_bit_and_the_machine_keeps_it.

Theorem certain_start (S : Type) (s : S) : not_known S [s] (fun _ => 1%R) = 0%R.
Proof. unfold not_known, rsum, lg. simpl. rewrite ln_1. unfold Rdiv. ring. Qed.
Print Assumptions watcher_bound.
Print Assumptions certain_start.

(* This is a lower bound on prices. Even with the same reversible
   measuring instruction, any natural number is an admissible price. *)
Theorem any_measure_price (price : demon_move -> nat) :
    halving_rule demon_step price demon_dec.
Proof.
  intros i D HD. specialize (demon_halving_rule i D HD) as H.
  eapply Nat.le_trans; [exact H|]. apply Nat.mul_le_mono_r.
  apply Nat.pow_le_mono_r; unfold demon_price; lia.
Qed.
Print Assumptions any_measure_price.
