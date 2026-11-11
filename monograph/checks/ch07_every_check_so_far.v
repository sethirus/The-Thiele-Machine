(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its checks, its bit and its stamp as Boolean sequences on the Coq
   standard library alone and does not import the foundation chain. *)
(** Chapter seven: the bit that keeps one question along a run.

    For one question asked again and again along a run, what you have to
    keep can be tiny.  Start a bit at yes, and at each check, set it to yes
    only if it was yes and this check passed too.  It says exactly whether
    every check so far passed, and a later failure turns it down for good.
    Put next to it a stamp that says "some check passed at some point" and
    stays up, and the two answer different questions.

    The checks are whatever the run does: whether the check at each tick
    passed, and nothing about them is fixed here.  After t ticks the bit has
    seen the checks at ticks 0 to t - 1, the checks so far.

      the_bit_says_whether_every_check_so_far_passed
                     the bit is yes after t ticks exactly when every check
                     at a tick below t passed.
      the_bit_is_the_and_of_the_checks_so_far
                     the same thing as one Boolean: the bit is the AND of
                     the checks so far.
      one_failure_turns_it_down_for_good
                     a check that fails turns the bit down at every later
                     tick.
      down_stays_down
                     once down, the bit never comes back up.
      the_stamp_says_whether_some_check_passed
                     the stamp is up after t ticks exactly when some check
                     at a tick below t passed.
      the_stamp_stays_up
                     once up, the stamp never comes down.
      they_answer_different_questions
                     a check that passes and then one that fails leave the
                     stamp up and the bit down. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(** Whether the check at each tick passed. *)
Definition checks := nat -> bool.

(** The bit: yes at the start, and after each check yes only if it was yes
    and this check passed too. *)
Fixpoint bit (c : checks) (t : nat) : bool :=
  match t with 0 => true | S t' => bit c t' && c t' end.

(** The stamp: down at the start, and up once some check has passed. *)
Fixpoint stamp (c : checks) (t : nat) : bool :=
  match t with 0 => false | S t' => stamp c t' || c t' end.

Theorem the_bit_says_whether_every_check_so_far_passed : forall c t,
  bit c t = true <-> (forall k, k < t -> c k = true).
Proof.
  intros c t. induction t as [| t IH]; simpl.
  - split; [intros _ k Hk; lia | reflexivity].
  - rewrite andb_true_iff, IH. split.
    + intros [Hall Ht] k Hk. destruct (Nat.eq_dec k t) as [-> | Hne]; [exact Ht |].
      apply Hall. lia.
    + intros Hall. split; [intros k Hk; apply Hall; lia | apply Hall; lia].
Qed.

Theorem the_bit_is_the_and_of_the_checks_so_far : forall c t,
  bit c t = forallb c (seq 0 t).
Proof.
  intros c t. induction t as [| t IH]; [reflexivity |].
  rewrite seq_S, forallb_app. simpl. rewrite IH, andb_true_r. reflexivity.
Qed.

Theorem one_failure_turns_it_down_for_good : forall c k t,
  c k = false -> k < t -> bit c t = false.
Proof.
  intros c k t Hk Hlt. destruct (bit c t) eqn:E; [| reflexivity].
  apply the_bit_says_whether_every_check_so_far_passed with (k := k) in E; [| exact Hlt].
  rewrite Hk in E. discriminate.
Qed.

Theorem down_stays_down : forall c t u,
  bit c t = false -> t <= u -> bit c u = false.
Proof.
  intros c t u Ht Hle. induction Hle as [| u Hle IH]; [exact Ht |].
  simpl. rewrite IH. reflexivity.
Qed.

Theorem the_stamp_says_whether_some_check_passed : forall c t,
  stamp c t = true <-> exists k, k < t /\ c k = true.
Proof.
  intros c t. induction t as [| t IH]; simpl.
  - split; [discriminate | intros [k [Hk _]]; lia].
  - rewrite orb_true_iff, IH. split.
    + intros [[k [Hk Ek]] | Et]; [exists k; split; [lia | exact Ek] | exists t; split; [lia | exact Et]].
    + intros [k [Hk Ek]]. destruct (Nat.eq_dec k t) as [-> | Hne]; [right; exact Ek |].
      left. exists k. split; [lia | exact Ek].
Qed.

Theorem the_stamp_stays_up : forall c t u,
  stamp c t = true -> t <= u -> stamp c u = true.
Proof.
  intros c t u Ht Hle. induction Hle as [| u Hle IH]; [exact Ht |].
  simpl. rewrite IH. reflexivity.
Qed.

(** A run whose first check passes and whose second fails. *)
Definition pass_then_fail : checks := fun k => Nat.eqb k 0.

Theorem they_answer_different_questions :
  stamp pass_then_fail 2 = true /\ bit pass_then_fail 2 = false.
Proof. split; reflexivity. Qed.

Print Assumptions the_bit_says_whether_every_check_so_far_passed.
Print Assumptions the_bit_is_the_and_of_the_checks_so_far.
Print Assumptions one_failure_turns_it_down_for_good.
Print Assumptions down_stays_down.
Print Assumptions the_stamp_says_whether_some_check_passed.
Print Assumptions the_stamp_stays_up.
Print Assumptions they_answer_different_questions.
