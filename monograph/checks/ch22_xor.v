(* SCOPE NOTE: standalone proof scope. The two-register example uses integer XOR and an arbitrary chain function. Its moves are defined here. *)
(* Chapter twenty-two: what a register can do that a penny can't.

   The penny game puts a whole answer in a register of its own.  A machine
   that never merges takes a step by adding the step's answer into a
   register, bit by bit without carrying, so that adding it again takes it
   back out.  Added into a blank register, that is a penny going on.  Added
   into a register that already holds a different answer, it leaves the two
   mixed, and the game has no penny for that.

   Here are two registers and the step as any function at all.  The play
   below makes nine moves that each undo themselves and one erasure, and ends
   holding the fifth link of the chain.  The game's wall for two pennies and
   one mark is the fourth (space_merge_law_two_pebbles, in ch22_toll.v).

     two_registers_and_one_mark_reach_five   the play ends on links 5 and 4
     the_register_holds_two_answers_mixed    after the fifth move the second
                                             register holds links 2 and 4 mixed
     every_other_move_undoes_itself          each move but the erasure, made
                                             twice, changes nothing
     the_erasure_lands_two_on_one            the erasure is a merge *)

Require Import ZArith.
Open Scope Z_scope.

Section Mixing.

  Variable h : Z -> Z.   (* the step *)
  Variable x0 : Z.       (* the input, always there *)

  Definition registers := (Z * Z)%type.

  (* Adding the answer to the input, or to what one register holds, into a register. *)
  Definition input_into_first (r : registers) : registers := (Z.lxor (fst r) (h x0), snd r).
  Definition first_into_second (r : registers) : registers := (fst r, Z.lxor (snd r) (h (fst r))).
  Definition second_into_first (r : registers) : registers := (Z.lxor (fst r) (h (snd r)), snd r).
  (* Throwing away what the first register holds: the mark. *)
  Definition erase_first (r : registers) : registers := (0, snd r).

  Definition link (n : nat) : Z := Nat.iter n h x0.

  Definition after_five_moves : registers :=
    let r1 := input_into_first (0, 0) in    (* 1 on *)
    let r2 := first_into_second r1 in       (* 2 on *)
    let r3 := input_into_first r2 in        (* 1 off, beside the input *)
    let r4 := second_into_first r3 in       (* 3 on: the game's wall *)
    first_into_second r4.                   (* 4 added into the register that holds 2 *)

  Definition the_play : registers :=
    let r6 := erase_first after_five_moves in   (* 3 thrown away: the one mark *)
    let r7 := input_into_first r6 in            (* 1 on again *)
    let r8 := first_into_second r7 in           (* 2 added into the mix, where it cancels *)
    let r9 := input_into_first r8 in            (* 1 off *)
    second_into_first r9.                       (* 5 on *)

  (* Adding the same thing in twice takes it back out, wherever it sits in the mix. *)
  Lemma added_twice_is_gone : forall a b, Z.lxor (Z.lxor a b) a = b.
  Proof.
    intros a b. rewrite (Z.lxor_comm a b), Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  Qed.

  Theorem the_register_holds_two_answers_mixed :
    after_five_moves = (link 3, Z.lxor (link 2) (link 4)).
  Proof.
    unfold after_five_moves, input_into_first, first_into_second, second_into_first, link; cbn.
    rewrite ?Z.lxor_0_l, ?Z.lxor_nilpotent, ?Z.lxor_0_l. reflexivity.
  Qed.

  Theorem two_registers_and_one_mark_reach_five :
    the_play = (link 5, link 4).
  Proof.
    unfold the_play. rewrite the_register_holds_two_answers_mixed.
    unfold erase_first, input_into_first, first_into_second, second_into_first, link; cbn.
    rewrite ?Z.lxor_0_l, added_twice_is_gone, Z.lxor_nilpotent, ?Z.lxor_0_l.
    reflexivity.
  Qed.

  Theorem every_other_move_undoes_itself : forall r,
    input_into_first (input_into_first r) = r /\
    first_into_second (first_into_second r) = r /\
    second_into_first (second_into_first r) = r.
  Proof.
    intros [a b]. unfold input_into_first, first_into_second, second_into_first; cbn.
    rewrite !Z.lxor_assoc, !Z.lxor_nilpotent, !Z.lxor_0_r. repeat split; reflexivity.
  Qed.

  Theorem the_erasure_lands_two_on_one :
    erase_first (0, 0) = erase_first (1, 0) /\ (0, 0) <> ((1, 0) : registers).
  Proof. split; [reflexivity | discriminate]. Qed.

End Mixing.

Print Assumptions two_registers_and_one_mark_reach_five.
Print Assumptions the_register_holds_two_answers_mixed.
Print Assumptions every_other_move_undoes_itself.
Print Assumptions the_erasure_lands_two_on_one.
