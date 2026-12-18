(** The card and the table of the register machine.

    RootMix.v writes a price on each instruction of the register machine
    by hand: 1 on Erase and on Keep, 0 on the steps that add an answer or
    one register into another.  Forced.v reads a price from a table: 1
    on an instruction that sends two different states to one.  Here the
    two are compared.  Unlike the strip and the graph, no condition on
    the states is needed: a free step pressed twice restores every row.

      the_mix_card_is_its_table
                           an instruction sends two different states to
                           one exactly when its card says 1.
      erase_merges_exactly_inside
                           on rows of n registers, Erase i sends two
                           different rows to one exactly when i < n.
      keep_merges_with_a_register
                           on rows of n registers, Keep sends two
                           different states to one exactly when n >= 1.

    So on the machine's own states the card is the table on every
    instruction.  On rows of a fixed length the card still says 1 on an
    Erase of a register that is not there, and on Keep with no
    registers; those change nothing. *)
From Coq Require Import NArith List Arith Lia Bool PeanoNat.
Require Import ch22_mixexact RootMix.
Import ListNotations.
Local Open Scope nat_scope.

Lemma upd_beyond i f R : length R <= i -> upd i f R = R.
Proof.
  revert i. induction R as [|r R IH]; intros i le; [reflexivity|].
  destruct i as [|i]; simpl in le; [lia|]. simpl. f_equal. apply IH. lia.
Qed.

Lemma upd_length i f R : length (upd i f R) = length R.
Proof.
  revert i. induction R as [|r R IH]; intros i; [reflexivity|].
  destruct i; simpl; [reflexivity|]. f_equal. apply IH.
Qed.

Lemma nth_ones n i : i < n -> nth i (repeat 1%N n) 0%N = 1%N.
Proof.
  revert i. induction n as [|n IH]; intros i lt; [lia|].
  destruct i; [reflexivity|]. simpl. apply IH. lia.
Qed.

Section Price.
Variable target : nat.

Definition merges_on (rows : list N -> Prop) (x : minstr) : Prop :=
  exists s t, rows (fst s) /\ rows (fst t) /\ s <> t /\
              mix_step target s x = mix_step target t x.

Lemma free_one_to_one x s t :
  mix_cost x = 0 -> mix_step target s x = mix_step target t x -> s = t.
Proof.
  destruct s as [R r], t as [R' r'].
  destruct x as [i|i k|i j|i|]; try discriminate; intros free E;
    unfold mix_step in E; simpl in E; injection E as E1 E2;
    rewrite (free_keeps_apart R R' _ free E1), E2; reflexivity.
Qed.

Lemma erase_on n i : i < n -> merges_on (fun R => length R = n) (Erase i).
Proof.
  intro lt. set (R := repeat 1%N n).
  assert (len : length R = n) by apply repeat_length.
  assert (nz : nth i R 0%N <> 0%N) by (unfold R; rewrite nth_ones by exact lt; discriminate).
  destruct (erase_merges i R ltac:(lia) nz) as [ne same].
  exists (R, false), (board R (Erase i), false). simpl.
  split; [exact len|]. split; [unfold board; rewrite upd_length; exact len|].
  split; [intro e; injection e as e; exact (ne e)|].
  unfold mix_step. exact (f_equal (fun B => (B, false)) same).
Qed.

Lemma keep_on n : 1 <= n -> merges_on (fun R => length R = n) Keep.
Proof.
  intro pos. set (R := e target :: repeat 0%N (n - 1)).
  assert (len : length R = n) by (unfold R; simpl; rewrite repeat_length; lia).
  exists (R, false), (R, true). simpl. split; [exact len|]. split; [exact len|].
  split; [discriminate|]. unfold mix_step. cbn [fst]. rewrite Pos.eqb_refl. reflexivity.
Qed.

Theorem the_mix_card_is_its_table x :
  merges_on (fun _ => True) x <-> mix_cost x = 1.
Proof.
  split.
  - intros (s & t & _ & _ & ne & E).
    destruct x as [i|i k|i j|i|]; try reflexivity;
      exfalso; apply ne; refine (free_one_to_one _ s t _ E); reflexivity.
  - destruct x as [i|i k|i j|i|]; try discriminate; intros _.
    + destruct (erase_on (S i) i ltac:(lia)) as (s & t & _ & _ & rest).
      exists s, t. auto.
    + destruct (keep_on 1 ltac:(lia)) as (s & t & _ & _ & rest).
      exists s, t. auto.
Qed.

Theorem erase_merges_exactly_inside n i :
  merges_on (fun R => length R = n) (Erase i) <-> i < n.
Proof.
  split; [|apply erase_on].
  intros ([R r] & [R' r'] & len & len' & ne & E). simpl in len, len'.
  destruct (Nat.lt_ge_cases i n) as [lt|ge]; [exact lt|].
  exfalso. apply ne.
  unfold mix_step in E. cbn [fst snd] in E. injection E as E1 E2.
  unfold board in E1. rewrite (upd_beyond i _ R), (upd_beyond i _ R') in E1 by lia.
  subst. reflexivity.
Qed.

Theorem keep_merges_with_a_register n :
  merges_on (fun R => length R = n) Keep <-> 1 <= n.
Proof.
  split; [|apply keep_on].
  intros ([R r] & [R' r'] & len & len' & ne & E). simpl in len, len'.
  destruct n; [|lia]. exfalso.
  destruct R; [|discriminate]. destruct R'; [|discriminate].
  unfold mix_step, holds in E. simpl in E. injection E as E. subst r'.
  apply ne. reflexivity.
Qed.

End Price.

Print Assumptions the_mix_card_is_its_table.
Print Assumptions erase_merges_exactly_inside.
Print Assumptions keep_merges_with_a_register.
