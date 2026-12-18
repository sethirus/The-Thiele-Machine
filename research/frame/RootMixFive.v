(* The five-register clock as shortest runs of the register machine.

   certificates/plain_five_replay.v rebuilds every time layer of the
   five-register game inside the kernel and proves that answers 29, 30 and
   31 first stand alone in a register at ticks 89, 97 and 105.  RootMix.v
   turns a first arrival time into the least number of instructions of a
   free run.  This file joins the two.

     five_register_runs   with five registers the shortest free runs that
                          leave answers 29, 30 and 31 alone in a register
                          have 89, 97 and 105 instructions. *)
From Coq Require Import NArith List Arith.
Require Import ch22_mixexact plain_five_replay.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import RootMix.

Theorem five_register_runs (target : nat) :
  shortest_free_run target 5 29 89 /\ shortest_free_run target 5 30 97 /\
  shortest_free_run target 5 31 105.
Proof.
  destruct KernelReplay.five_registers_29_30_31 as (a & b & c).
  repeat split; apply first_arrival_is_the_shortest_free_run; assumption.
Qed.

Print Assumptions five_register_runs.
