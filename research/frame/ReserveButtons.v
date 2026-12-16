(* Row 92i. None is shut. A button empties its own place into shut
   and refills the place from its list. *)
From Coq Require Import List Bool Arith Lia.
From Kernel Require Import AxCore AxThiele.
Import ListNotations.

Section Buttons.
Variable m : nat.
Definition key := {i : nat | i < m+2}.
Definition arrivals (i : nat) :=
  match i with
  | 0 => [m+1]
  | 1 => [0;m;m+1]
  | S (S j) => [j;S j]
  end.

Definition press (s : option key) (a : key) : option key :=
  match s with
  | None => None
  | Some x =>
    let i := proj1_sig a in
    let j := proj1_sig x in
    if Nat.eqb j i then None else
    if existsb (Nat.eqb j) (arrivals i) then Some a else s
  end.

Definition shut (s : option key) : bool :=
  match s with None => true | Some _ => false end.

Definition reserve_machine := mk_axsys bool two_pre (option key) key
  press (fun _ => 1) shut.

Theorem member : ax_thiele reserve_machine (fun _ => True).
Proof.
  split; [intros s i _; apply le_n|].
  split.
  - intros [x|] i; reflexivity.
  - assert (pos : 0 < m+2) by lia.
    pose (z := exist (fun i => i < m+2) 0 pos).
    exists (Some z),[z]. split; [exact I|discriminate].
Qed.
End Buttons.
Print Assumptions member.
