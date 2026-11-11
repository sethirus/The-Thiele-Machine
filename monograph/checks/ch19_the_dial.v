(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states the dial, its surroundings and the washing out of a phase as rational
   arithmetic on the Coq standard library alone and does not import the foundation
   chain.  Nothing here is about heat. *)
(** A dial that loses its phase.

    Chapter nineteen takes two states of a dial that are as different as two
    states can be, differing only in their phase, and lets the surroundings
    wash the phase out.  Washed out completely, the dial on its own ends up
    the same from either start.  Washed out gradually, the two only get
    harder to tell apart, and never exactly equal at any finite time.  So an
    exact merge in a part, a slow loss of what you could tell apart, and a
    flow of heat are three different claims.

    The dial is one quantum bit.  Its own description is the two-by-two
    table quantum mechanics writes for a part on its own (what's left of the
    whole once the surroundings are summed over).  The phases here are plus
    and minus one, so every number in it is rational.  The whole is the dial
    and one bit of surroundings, written as its four amplitudes, leaving out
    the common factor of one over the square root of two.

      as_different_as_two_states_can_be
                     the dial's two states, plus and minus, have overlap
                     nothing: no test confuses them.
      washed_out_completely_they_land_on_one
                     with the phase washed out completely, the dial's two
                     descriptions are the same.
      the_whole_stays_one_to_one, the_whole_keeps_them_apart,
      the_dial_alone_lands_on_one
                     the washing done by the surroundings: the dial flips a
                     bit of surroundings when it reads one.  That step can
                     be undone, the two whole states stay as different as
                     before, and the dial on its own lands on one.
      a_gradual_tick_from_a_whole_that_loses_nothing
                     a gentler step, turning the bit of surroundings part of
                     the way (three fifths and four fifths), can be undone
                     too, and leaves three fifths of the phase.
      washed_out_gradually_they_never_land_on_one
      and_they_get_harder_to_tell_apart
                     keeping any share of the phase that's more than nothing
                     and less than all of it, tick after tick: after any
                     number of ticks the two descriptions still differ, and
                     the difference shrinks every tick. *)

From Coq Require Import QArith.

Open Scope Q_scope.

(** * The dial's own description *)

Record dial := { d00 : Q; d01 : Q; d10 : Q; d11 : Q }.

Definition same (m n : dial) : Prop :=
  d00 m == d00 n /\ d01 m == d01 n /\ d10 m == d10 n /\ d11 m == d11 n.

Definition plus : dial := {| d00 := 1 # 2; d01 := 1 # 2; d10 := 1 # 2; d11 := 1 # 2 |}.
Definition minus : dial := {| d00 := 1 # 2; d01 := - (1 # 2); d10 := - (1 # 2); d11 := 1 # 2 |}.

(** The overlap of two descriptions: one for a state with itself, nothing
    for two states no test confuses. *)
Definition overlap (m n : dial) : Q :=
  d00 m * d00 n + d01 m * d10 n + d10 m * d01 n + d11 m * d11 n.

Theorem as_different_as_two_states_can_be :
  overlap plus minus == 0 /\ overlap plus plus == 1 /\ overlap minus minus == 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Washing out the phase, keeping the share l of it. *)
Definition wash (l : Q) (m : dial) : dial :=
  {| d00 := d00 m; d01 := l * d01 m; d10 := l * d10 m; d11 := d11 m |}.

Theorem washed_out_completely_they_land_on_one :
  same (wash 0 plus) (wash 0 minus) /\ ~ same plus minus.
Proof.
  split.
  - repeat split; vm_compute; reflexivity.
  - intros [_ [H _]]. vm_compute in H. discriminate H.
Qed.

(** * The whole: the dial and one bit of surroundings *)

(** Amplitudes, the dial's bit first: a00 for 0 and 0, a01 for 0 and 1, a10
    for 1 and 0, a11 for 1 and 1. *)
Record whole := { a00 : Q; a01 : Q; a10 : Q; a11 : Q }.

(** The dial's own description of a whole state. *)
Definition dial_of (v : whole) : dial :=
  {| d00 := (1 # 2) * (a00 v * a00 v + a01 v * a01 v);
     d01 := (1 # 2) * (a00 v * a10 v + a01 v * a11 v);
     d10 := (1 # 2) * (a10 v * a00 v + a11 v * a01 v);
     d11 := (1 # 2) * (a10 v * a10 v + a11 v * a11 v) |}.

(** The overlap of two whole states. *)
Definition inner (v w : whole) : Q :=
  (1 # 2) * (a00 v * a00 w + a01 v * a01 w + a10 v * a10 w + a11 v * a11 w).

(** The dial plus or minus, beside surroundings reading 0. *)
Definition start_plus : whole := {| a00 := 1; a01 := 0; a10 := 1; a11 := 0 |}.
Definition start_minus : whole := {| a00 := 1; a01 := 0; a10 := -1; a11 := 0 |}.

Lemma the_starts_are_plus_and_minus :
  same (dial_of start_plus) plus /\ same (dial_of start_minus) minus /\
  inner start_plus start_minus == 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The surroundings copy the dial's bit: when the dial reads one, its bit of
    surroundings flips. *)
Definition copy (v : whole) : whole := {| a00 := a00 v; a01 := a01 v; a10 := a11 v; a11 := a10 v |}.

Theorem the_whole_stays_one_to_one : forall v, copy (copy v) = v.
Proof. intros [x y z w]. reflexivity. Qed.

Corollary copy_lands_nothing_two_on_one : forall v w, copy v = copy w -> v = w.
Proof. intros v w H. rewrite <- (the_whole_stays_one_to_one v), <- (the_whole_stays_one_to_one w), H. reflexivity. Qed.

Theorem the_whole_keeps_them_apart : inner (copy start_plus) (copy start_minus) == 0.
Proof. vm_compute. reflexivity. Qed.

Theorem the_dial_alone_lands_on_one :
  same (dial_of (copy start_plus)) (dial_of (copy start_minus)) /\
  same (dial_of (copy start_plus)) (wash 0 plus) /\
  ~ same (dial_of start_plus) (dial_of start_minus).
Proof.
  split; [| split].
  - repeat split; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
  - intros [_ [H _]]. vm_compute in H. discriminate H.
Qed.

(** A gentler step: when the dial reads one, its bit of surroundings turns
    part of the way, three fifths staying and four fifths moving. *)
Definition turn (v : whole) : whole :=
  {| a00 := a00 v; a01 := a01 v;
     a10 := (3 # 5) * a10 v - (4 # 5) * a11 v; a11 := (4 # 5) * a10 v + (3 # 5) * a11 v |}.

Definition turn_back (v : whole) : whole :=
  {| a00 := a00 v; a01 := a01 v;
     a10 := (3 # 5) * a10 v + (4 # 5) * a11 v; a11 := - (4 # 5) * a10 v + (3 # 5) * a11 v |}.

Theorem a_gradual_tick_from_a_whole_that_loses_nothing :
  (forall v, a00 (turn_back (turn v)) == a00 v /\ a01 (turn_back (turn v)) == a01 v /\
             a10 (turn_back (turn v)) == a10 v /\ a11 (turn_back (turn v)) == a11 v) /\
  same (dial_of (turn start_plus)) (wash (3 # 5) plus) /\
  same (dial_of (turn start_minus)) (wash (3 # 5) minus).
Proof.
  split; [| split].
  - intros [x y z w]. simpl. repeat split; ring.
  - repeat split; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Qed.

(** * Washing out tick after tick *)

Section Gradual.

Variable l : Q.
Hypothesis l_pos : 0 < l.
Hypothesis l_lt_1 : l < 1.

Definition after (n : nat) (m : dial) : dial := Nat.iter n (wash l) m.

(** What's left to tell plus from minus by, after n ticks. *)
Definition gap (n : nat) : Q := d01 (after n plus) - d01 (after n minus).

Lemma gap_start : gap 0 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma gap_step : forall n, gap (S n) == l * gap n.
Proof. intro n. unfold gap, after. simpl. ring. Qed.

Lemma gap_pos : forall n, 0 < gap n.
Proof.
  induction n as [| n IH].
  - rewrite gap_start. reflexivity.
  - rewrite gap_step. apply Qmult_lt_0_compat; assumption.
Qed.

Theorem washed_out_gradually_they_never_land_on_one : forall n,
  ~ same (after n plus) (after n minus).
Proof.
  intros n [_ [H _]]. pose proof (gap_pos n) as P.
  assert (G : gap n == 0) by (unfold gap; rewrite H; ring).
  rewrite G in P. apply (Qlt_irrefl 0). exact P.
Qed.

Theorem and_they_get_harder_to_tell_apart : forall n, gap (S n) < gap n.
Proof.
  intro n. rewrite gap_step. pose proof (gap_pos n) as P.
  apply (Qmult_lt_r l 1 (gap n) P) in l_lt_1. rewrite Qmult_1_l in l_lt_1. exact l_lt_1.
Qed.

End Gradual.

Print Assumptions as_different_as_two_states_can_be.
Print Assumptions washed_out_completely_they_land_on_one.
Print Assumptions the_starts_are_plus_and_minus.
Print Assumptions the_whole_stays_one_to_one.
Print Assumptions copy_lands_nothing_two_on_one.
Print Assumptions the_whole_keeps_them_apart.
Print Assumptions the_dial_alone_lands_on_one.
Print Assumptions a_gradual_tick_from_a_whole_that_loses_nothing.
Print Assumptions gap_start.
Print Assumptions gap_step.
Print Assumptions gap_pos.
Print Assumptions washed_out_gradually_they_never_land_on_one.
Print Assumptions and_they_get_harder_to_tell_apart.
