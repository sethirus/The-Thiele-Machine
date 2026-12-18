(* The tree machine's prices at every height from 1 to 133.

   stem/Jump.v proves [prices_through_133]: the game's price for covering
   the root of the complete binary tree of height h with h + 2 pennies is
   exactly [price h] for 1 <= h <= 133.  RootTree.v turns an exact game
   price into the machine's run prices.  This file joins the two.

     tree_run_prices     for 1 <= h <= 133 the least total price of a run
                         that covers the root is [price h], and the least
                         total price of a run that keeps the root's answer
                         is [price h] + 1. *)
From Coq Require Import List Arith Lia.
Require Import ch22_toll ch22_settle TreeHome TreePrices Jump.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import RootGraph RootTree.
Import ListNotations.

Theorem tree_run_prices h : 1 <= h <= 133 ->
  (exists tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) /\ In 1 D /\
     ax_total (X:=tree h) tr = price h) /\
  (exists tr D, ax_run (X:=tree h) tr ([], false) = (D, true) /\
     ax_total (X:=tree h) tr = price h + 1) /\
  (forall tr D r, ax_run (X:=tree h) tr ([], false) = (D, r) -> In 1 D ->
     price h <= ax_total (X:=tree h) tr) /\
  (forall tr D, ax_run (X:=tree h) tr ([], false) = (D, true) ->
     price h + 1 <= ax_total (X:=tree h) tr).
Proof. intro range. exact (tree_exact_at h (prices_through_133 h range)). Qed.

Print Assumptions tree_run_prices.
