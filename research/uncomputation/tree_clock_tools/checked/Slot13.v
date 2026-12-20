(* Height six, thirteen places: every clean play has at least 667 moves.
   The whole clipped-peak calculation of slot_bound.cpp (6 13 5 --audit)
   is rebuilt by SlotGen and passed through the proved test certify. *)
From Coq Require Import List Arith PArith NArith.
Require Import ch22_tree_floors TreeView Fold Crossing SlotGen SlotCertify Thirteen.
Import ListNotations.

(* Distance columns and extra searches per level, as in slot_bound.cpp. *)
Definition plans13 :=
  [Plan 2 []; Plan 2 []; Plan 2 [];
   Plan 2 [Spec 0 10 1; Spec 0 9 1; Spec 0 11 1];
   Plan 5 [Spec 9 6 3; Spec 10 7 3; Spec 11 8 4]].
Example plans13_rule : plans13 = slot_plans 13 6.
Proof. reflexivity. Qed.

Lemma passes13 : certify 13 5 667 plans13 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem slot13 : bounds 6 13 0 (Some 667).
Proof. exact (certify_ok 13 5 667 plans13 passes13). Qed.

Definition clean13 ms := legal 127 (heap_kids 127) 13 empty ms /\
                         forall u, u<127 -> (run empty ms u = true <-> u=0).
Theorem clean_thirteen : (forall ms, clean13 ms -> 667 <= length ms) /\
                         (exists ms, clean13 ms /\ length ms=667).
Proof.
  split.
  - intros ms [L C]. pose proof (proj2 (C 0 (Nat.lt_0_succ _)) eq_refl) as H.
    exact (proj2 (slot13 ms L H) C).
  - destruct eleven_turns as [L [C D]]. exists turns. exact (conj (conj L C) D).
Qed.
Print Assumptions clean_thirteen.
