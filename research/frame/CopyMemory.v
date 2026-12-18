(** A memory in the closed world.

    A bit is kept as three copies.  Noise flips copies.  In the closed
    world noise is not a loss: the whole, the copies beside the bits of
    noise from outside, loses nothing.  What noise does is bring the
    outside in.  Seen alone, the copies can no longer tell where they
    started, and the stored bit, read by majority, can fall as well as
    rise.  So a memory is not a Thiele machine.  Its reading does not
    stay.

    Keeping the bit takes a correction: set all three copies to the
    majority.  That move sends four states to one.  By Closed.v it needs
    four blank outside states, two bits, at each round, and four are
    enough.  Those two bits are the two parity checks a three-copy code
    measures.  Correction repairs any one flip. *)

From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import Forced Closed.
Import ListNotations.

Definition copies := (bool * bool * bool)%type.

Definition flip (v e : copies) : copies :=
  match v, e with
  | (a, b, c), (x, y, z) => (xorb a x, xorb b y, xorb c z)
  end.

Definition majority (v : copies) : bool :=
  match v with (a, b, c) => (a && b) || (b && c) || (a && c) end.

Definition stored (b : bool) : copies := (b, b, b).

Definition correct (v : copies) : copies := stored (majority v).

(** Noise on the whole loses nothing. *)
Theorem noise_on_the_whole_is_lossless (p q : copies * copies) :
  (flip (fst p) (snd p), snd p) = (flip (fst q) (snd q), snd q) -> p = q.
Proof.
  destruct p as [[[a b] c] [[x y] z]], q as [[[a' b'] c'] [[x' y'] z']].
  simpl. intros same. injection same.
  destruct a, b, c, x, y, z, a', b', c', x', y', z'; simpl; intros; congruence.
Qed.

(** Seen alone, the copies cannot tell where they started: any two
    starts can end the same, for some noise. *)
Theorem noise_hides_the_start (u v : copies) :
  exists e e', flip u e = flip v e'.
Proof.
  exists u, v. destruct u as [[a b] c], v as [[a' b'] c'].
  destruct a, b, c, a', b', c'; reflexivity.
Qed.

(** The stored bit can fall and can rise under one round of noise. *)
Theorem the_stored_bit_does_not_stay :
  majority (flip (stored true) (true, true, false)) = false /\
  majority (flip (stored false) (true, true, false)) = true.
Proof. split; reflexivity. Qed.

Definition box : AxSys bool two_pre :=
  mk_axsys bool two_pre copies unit (fun v _ => correct v) (fun _ => 0) majority.

Definition all_copies : list copies :=
  [(false, false, false); (false, false, true); (false, true, false); (false, true, true);
   (true, false, false); (true, false, true); (true, true, false); (true, true, true)].

Definition copies_dec : forall u v : copies, {u = v} + {u <> v}.
Proof. decide equality; [|decide equality]; apply bool_dec. Defined.

Lemma all_copies_finite : ax_finite box all_copies.
Proof.
  split.
  - repeat constructor; simpl; intuition discriminate.
  - intros [[[] []] []]; simpl; tauto.
Qed.

Theorem correction_sends_four_to_one :
  fan box all_copies copies_dec tt = 4 /\ Nat.log2_up 4 = 2.
Proof. split; reflexivity. Qed.

(** Run with blank outside room, correction needs four blank outside
    states. *)
Theorem correction_needs_four_blank_outside_states
  (E : Type) (outs : list E) (h : copies * E -> copies * E) (e0 : E) :
  (forall e, In e outs) ->
  (forall s e, fst (h (s, e)) = correct s) ->
  (forall a b, h (a, e0) = h (b, e0) -> a = b) ->
  4 <= length outs.
Proof.
  intros every sees fresh.
  rewrite <- (proj1 correction_sends_four_to_one).
  exact (blank_room_covers_the_merge bool two_pre box all_copies all_copies_finite copies_dec
           E outs every tt h sees e0 fresh).
Qed.

(** Four are enough. *)
Theorem four_blank_outside_states_are_enough :
  exists g : copies -> nat, (forall s, g s < 4) /\
    forall a b, (correct a, g a) = (correct b, g b) -> a = b.
Proof.
  destruct (fresh_room_is_enough bool two_pre box all_copies all_copies_finite copies_dec tt)
    as [g [small apart]].
  rewrite (proj1 correction_sends_four_to_one) in small.
  exists g. split; [exact small | exact apart].
Qed.

Definition weight (e : copies) : nat :=
  match e with (x, y, z) => (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) end.

(** Correction repairs any one flip of a stored bit. *)
Theorem correction_repairs_one_flip (b : bool) (e : copies) :
  weight e <= 1 -> correct (flip (stored b) e) = stored b.
Proof.
  destruct e as [[x y] z]. destruct b, x, y, z; simpl; intros w; try reflexivity; lia.
Qed.

(** Two flips are beyond it. *)
Theorem two_flips_are_beyond_one_correction :
  correct (flip (stored true) (true, true, false)) = stored false.
Proof. reflexivity. Qed.

Print Assumptions noise_on_the_whole_is_lossless.
Print Assumptions noise_hides_the_start.
Print Assumptions the_stored_bit_does_not_stay.
Print Assumptions correction_sends_four_to_one.
Print Assumptions correction_needs_four_blank_outside_states.
Print Assumptions four_blank_outside_states_are_enough.
Print Assumptions correction_repairs_one_flip.
Print Assumptions two_flips_are_beyond_one_correction.
