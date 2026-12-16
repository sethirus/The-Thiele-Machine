(* Ordered disjoint cuts in a full tree. A paid child of height j uses
   2^j leaves and leaves one occupied site for all subsequent children.
   The final group with m uncovered leaves and i cuts needs 2(m+i)-1.
   This file verifies the numerical exclusion on cut lists. The passage
   from plays to these lists is proved separately in cut_price.md. *)
From Coq Require Import List Arith Lia.
Require Import ch22_toll Earlier.
Import ListNotations.

Inductive layout : nat -> nat -> nat -> nat -> nat -> Prop :=
| finish h s i m : 2*(m+i) <= s+1 -> layout h s i m 0
| next h s i m j b c : 0 < j < h -> 2^j <= m ->
    layout j (s-i) 0 (2^j) b ->
    layout h s (S i) (m-2^j) c ->
    layout h s i m (1+b+c).

Lemma space h s i m a : layout h s i m a -> 2*i <= s+1.
Proof. induction 1; lia. Qed.

Definition col (n:nat) (f:nat -> nat) := map f (seq 0 (S n)).
Lemma lookup n f i : i <= n -> nth i (col n f) 0 = f i.
Proof.
 intros H. unfold col. rewrite (nth_indep _ _ (f 0)) by (rewrite map_length, seq_length; lia).
 rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Definition rates := list (list nat).
Definition ask (r:rates) j s := nth s (nth j r []) 0.
Definition bid (r:rates) s i m (rest:list nat) j :=
 if 2^j <=? m then 1 + ask r j (s-i) + nth (m-2^j) rest 0 else 100.

Fixpoint line (r:rates) h s fuel : list nat :=
 let i := s-fuel in
 let fallback := if fuel =? 0 then [] else seq 1 (h-1) in
 let rest := match fuel with 0 => [] | S k => line r h s k end in
 col (2^h) (fun m => if 2*(m+i) <=? s+1 then 0 else
    fold_right Nat.min 100 (map (bid r s i m rest) fallback)).

Lemma bid_bound (f:nat -> nat) j l : In j l ->
 fold_right Nat.min 100 (map f l) <= f j.
Proof.
 induction l; simpl; intros H; [contradiction|].
 destruct H as [->|H]; [apply Nat.le_min_l|].
 eapply Nat.le_trans; [apply Nat.le_min_r|auto].
Qed.

Definition price r h s := nth (2^h) (line r h s s) 0.
Fixpoint bank n : rates :=
 match n with
 | 0 => []
 | S h => let r := bank h in r ++ [col 16 (price r h)]
 end.

Lemma bank_size n : length (bank n) = n.
Proof. induction n; [auto|]. cbn [bank]. rewrite app_length, IHn. simpl; lia. Qed.

Lemma previous n j s : j<n -> ask (bank n) j s = ask (bank (S j)) j s.
Proof.
 induction n; intros H; [lia|].
 destruct (Nat.eq_dec n j) as [->|L]; [auto|].
 rewrite <- IHn by lia. unfold ask. cbn [bank].
 rewrite app_nth1 by (rewrite bank_size;lia). reflexivity.
Qed.

Lemma new_entry j s : s<=16 -> ask (bank (S j)) j s = price (bank j) j s.
Proof.
 intros H. unfold ask. cbn [bank].
 rewrite app_nth2 by (rewrite bank_size;lia). rewrite bank_size,Nat.sub_diag.
 change (nth s (col 16 (price (bank j) j)) 0 = price (bank j) j s). apply lookup; auto.
Qed.

Theorem lower h s i m a : layout h s i m a -> s<=16 -> m<=2^h ->
 nth m (line (bank h) h s (s-i)) 0 <= a.
Proof.
 intro P; induction P as [h s i m E|h s i m j b c J M B IB C IC]; intros S0 H.
 - assert (Q:i<=s) by lia.
   destruct (s-i) eqn:D; cbn [line]; rewrite lookup by auto;
   rewrite (proj2 (Nat.leb_le _ _)) by lia; lia.
 - pose proof (space _ _ _ _ _ C).
   assert (Q:i<s) by lia.
   specialize (IB ltac:(lia) (le_n _)). specialize (IC S0 ltac:(lia)).
   replace (s-i) with (S (s-S i)) by lia.
   cbn [line]. rewrite lookup by auto.
   replace (s-S (s-S i)) with i by lia.
   destruct (2*(m+i) <=? s+1); [lia|].
   eapply Nat.le_trans; [apply (bid_bound _ j);apply in_seq;lia|].
   unfold bid. rewrite (proj2 (Nat.leb_le _ _) M).
   rewrite previous by lia. rewrite new_entry by lia.
   unfold price. rewrite Nat.sub_0_r in IB. lia.
Qed.

Definition examples :=
 let r := bank 9 in
 [ask r 7 14; ask r 7 15; ask r 8 15; ask r 8 16].
Theorem checks : examples = [33;31;65;60].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions lower.
Print Assumptions checks.

Theorem bound_at h s b : h<9 -> s<=16 -> layout h s 0 (2^h) b ->
 ask (bank 9) h s <= b.
Proof.
 intros H S0 P. rewrite previous by auto. rewrite new_entry by auto.
 pose proof (lower _ _ _ _ _ P S0 (le_n _)) as L.
 rewrite Nat.sub_0_r in L. exact L.
Qed.

Theorem four_prices :
 (forall b, layout 7 14 0 (2^7) b -> 33 <= b) /\
 (forall b, layout 7 15 0 (2^7) b -> 31 <= b) /\
 (forall b, layout 8 15 0 (2^8) b -> 65 <= b) /\
 (forall b, layout 8 16 0 (2^8) b -> 60 <= b).
Proof.

 assert (R:forall h s b, h<9 -> s<=16 -> layout h s 0 (2^h) b ->
                 ask (bank 9) h s <= b) by exact bound_at.
 pose proof checks as C. unfold examples in C.
 remember (bank 9) as r in R,C. clear Heqr.
 injection C as A B D E. repeat split; intros b P.
 - rewrite <- A. apply R; auto; lia.
 - rewrite <- B. apply R; auto; lia.
 - rewrite <- D. apply R; auto; lia.
 - rewrite <- E. apply R; auto; lia.
Qed.
Print Assumptions four_prices.

(* Compare the price of actual numbered plays with every ordered
   layout at the same stock and with one fewer place. *)
Definition wins h s ticks gap :=
 exists w p, gplay (tpreds h) s [] w p [1] /\ length w=ticks /\
   (forall b, layout h s 0 (2^h) b -> p<=b) /\
   (forall b, layout h (s-1) 0 (2^h) b -> p+gap<=b).

Theorem examples_on_boards : wins 7 15 509 2 /\ wins 8 16 1021 5.
Proof.
 destruct four_prices as (A&B&C&D). split.
 - destruct small7 as (w&L&T). exists w,31. split;[exact L|].
   split;[exact T|]. split;[exact B|exact A].
 - destruct small8 as (w&L&T). exists w,60. split;[exact L|].
   split;[exact T|]. split;[exact D|exact C].
Qed.
Print Assumptions examples_on_boards.
