(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its machine, its prices and the halving rule as definitions on the Coq
   standard library alone and does not import the foundation chain. *)
(** Chapter fifteen: the halving rule and the landing piles.

    Chapter three's halving rule says each unit of cost pays for at most one
    halving.  Read on one move: hand the move any list of different states,
    and it lands them on at least one in two to the price as many places
    ([halving_rule]).  A landing pile of a move is states the move sends to
    one place.  Chapter fifteen says the rule holds exactly when no landing
    pile of a move has more than two to the power of its price in it, and
    that this holds on a machine of any size.

    The machine is any states and any moves, finite or not, with a test for
    whether two states are the same.  A pile has more than K in it when K + 1
    different states land on one place ([no_pile_too_big]), so on an endless
    machine a pile may be endless and the bound still reads on every finite
    part of it.

      the_halving_rule_keeps_piles_small
                     under the halving rule, no landing pile has more than
                     two to the price in it.
      small_piles_give_the_halving_rule
                     and when no landing pile has more than two to the
                     price in it, the halving rule holds.
      the_halving_rule_holds_exactly_when_no_pile_is_too_big
                     both ways together.
      halving_every_number_costs_one, halving_every_number_is_not_free
                     an endless machine: the move that sends every number to
                     half of it, rounded down, lands its piles in twos, so a
                     price of one meets the rule and a price of zero
                     doesn't. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Section Piles.

Variables State Move : Type.
Variable step : State -> Move -> State.
Variable price : Move -> nat.
Variable same : forall a b : State, {a = b} + {a <> b}.

(** How many different places move i lands the states of D on. *)
Definition places (i : Move) (D : list State) : nat :=
  length (nodup same (map (fun s => step s i) D)).

(** The halving rule, read on every move and every list of different
    states. *)
Definition halving_rule : Prop :=
  forall i D, NoDup D -> length D <= 2 ^ price i * places i D.

(** Every state of D is one move i sends to y. *)
Definition lands_on (i : Move) (y : State) (D : list State) : Prop :=
  forall s, In s D -> step s i = y.

(** No landing pile has more than two to the price in it. *)
Definition no_pile_too_big : Prop :=
  forall i y D, NoDup D -> lands_on i y D -> length D <= 2 ^ price i.

(** Whether move i sends x to y. *)
Definition in_pile (i : Move) (y x : State) : bool :=
  if same (step x i) y then true else false.

Lemma a_pile_lands_on_one_place : forall i y D,
  lands_on i y D -> places i D <= 1.
Proof.
  intros i y D Hl. unfold places. change 1 with (length [y]).
  apply NoDup_incl_length; [apply NoDup_nodup |].
  intros z Hz. apply nodup_In, in_map_iff in Hz as [x [<- Hx]].
  rewrite (Hl x Hx). left. reflexivity.
Qed.

Theorem the_halving_rule_keeps_piles_small : halving_rule -> no_pile_too_big.
Proof.
  intros H i y D HD Hl.
  pose proof (H i D HD) as Hh. pose proof (a_pile_lands_on_one_place i y D Hl) as H1.
  assert (2 ^ price i * places i D <= 2 ^ price i * 1) by (apply Nat.mul_le_mono_l; exact H1).
  lia.
Qed.

Lemma split_by_a_test : forall (p : State -> bool) (l : list State),
  length (filter p l) + length (filter (fun x => negb (p x)) l) = length l.
Proof.
  intros p l. induction l as [| x xs IH]; simpl; [reflexivity |].
  destruct (p x); simpl; lia.
Qed.

(** The piles add up: a list with at most K of its states in each pile has
    at most K times as many states as it has places. *)
Lemma the_piles_add_up : forall i K D,
  NoDup D ->
  (forall y, length (filter (in_pile i y) D) <= K) ->
  length D <= K * places i D.
Proof.
  intros i K D.
  remember (length D) as n eqn:Hn.
  revert D Hn.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0).
  intros D Hn HD Hpile.
  destruct D as [| x xs].
  - simpl in Hn. subst n. simpl. lia.
  - set (y := step x i).
    set (B := filter (fun z => negb (in_pile i y z)) (x :: xs)).
    assert (Hsplit := split_by_a_test (in_pile i y) (x :: xs)).
    assert (HA : length (filter (in_pile i y) (x :: xs)) <= K) by apply Hpile.
    assert (HxA : In x (filter (in_pile i y) (x :: xs))).
    { apply filter_In. split; [left; reflexivity |].
      unfold in_pile. destruct (same (step x i) y); [reflexivity | contradiction]. }
    assert (HAlen : 1 <= length (filter (in_pile i y) (x :: xs))).
    { destruct (filter (in_pile i y) (x :: xs)); [contradiction | simpl; lia]. }
    assert (HBlt : length B < n) by (unfold B; lia).
    assert (HB : NoDup B) by (apply NoDup_filter; exact HD).
    assert (HpileB : forall z, length (filter (in_pile i z) B) <= K).
    { intro z. apply Nat.le_trans with (m := length (filter (in_pile i z) (x :: xs))).
      - apply NoDup_incl_length.
        + apply NoDup_filter. exact HB.
        + intros w Hw. apply filter_In in Hw as [HwB Hwz].
          apply filter_In. split; [| exact Hwz].
          unfold B in HwB. apply filter_In in HwB as [Hw _]. exact Hw.
      - apply Hpile. }
    pose proof (IH (length B) HBlt B eq_refl HB HpileB) as HIH.
    assert (Hplaces : length (y :: nodup same (map (fun s => step s i) B))
                      <= length (nodup same (map (fun s => step s i) (x :: xs)))).
    { apply NoDup_incl_length.
      - constructor; [| apply NoDup_nodup].
        intro Hin. apply nodup_In in Hin.
        apply in_map_iff in Hin as [w [Hwy HwB]].
        unfold B in HwB. apply filter_In in HwB as [_ Hneg].
        unfold in_pile in Hneg. rewrite Hwy in Hneg.
        destruct (same y y); [discriminate | contradiction].
      - intros z [<- | Hz].
        + apply nodup_In. apply in_map_iff. exists x. split; [reflexivity | left; reflexivity].
        + apply nodup_In. apply nodup_In in Hz.
          apply in_map_iff in Hz as [w [<- HwB]].
          apply in_map_iff. exists w. split; [reflexivity |].
          unfold B in HwB. apply filter_In in HwB as [Hw _]. exact Hw. }
    simpl length in Hplaces.
    unfold places in HIH |- *.
    rewrite <- Hsplit in Hn. fold B in Hn.
    assert (Hmul : K * S (length (nodup same (map (fun s => step s i) B)))
                   <= K * length (nodup same (map (fun s => step s i) (x :: xs))))
      by (apply Nat.mul_le_mono_l; exact Hplaces).
    rewrite Nat.mul_succ_r in Hmul.
    lia.
Qed.

Theorem small_piles_give_the_halving_rule : no_pile_too_big -> halving_rule.
Proof.
  intros H i D HD. apply the_piles_add_up; [exact HD |].
  intro y. apply (H i y); [apply NoDup_filter; exact HD |].
  intros s Hs. apply filter_In in Hs as [_ Hs].
  unfold in_pile in Hs. destruct (same (step s i) y); [assumption | discriminate].
Qed.

Theorem the_halving_rule_holds_exactly_when_no_pile_is_too_big :
  halving_rule <-> no_pile_too_big.
Proof.
  split; [apply the_halving_rule_keeps_piles_small | apply small_piles_give_the_halving_rule].
Qed.

End Piles.

(* ---------- an endless machine ---------- *)

(** One move on every number: send it to half of it, rounded down. *)
Definition halve (n : nat) (_ : unit) : nat := Nat.div2 n.

Theorem halving_every_number_costs_one :
  halving_rule nat unit halve (fun _ => 1) Nat.eq_dec.
Proof.
  apply small_piles_give_the_halving_rule. intros i y D HD Hl. simpl.
  change 2 with (length [2 * y; 2 * y + 1]).
  apply NoDup_incl_length; [exact HD |].
  intros s Hs. specialize (Hl s Hs). unfold halve in Hl.
  pose proof (Nat.div2_odd s) as Hs2. rewrite Hl in Hs2.
  destruct (Nat.odd s); simpl in Hs2; [right; left; lia | left; lia].
Qed.

Theorem halving_every_number_is_not_free :
  ~ halving_rule nat unit halve (fun _ => 0) Nat.eq_dec.
Proof.
  intro H. assert (HD : NoDup [0; 1]).
  { constructor; [simpl; intuition discriminate | constructor; [simpl; tauto | constructor]]. }
  specialize (H tt [0; 1] HD). cbn in H. lia.
Qed.

Print Assumptions a_pile_lands_on_one_place.
Print Assumptions the_halving_rule_keeps_piles_small.
Print Assumptions split_by_a_test.
Print Assumptions the_piles_add_up.
Print Assumptions small_piles_give_the_halving_rule.
Print Assumptions the_halving_rule_holds_exactly_when_no_pile_is_too_big.
Print Assumptions halving_every_number_costs_one.
Print Assumptions halving_every_number_is_not_free.
