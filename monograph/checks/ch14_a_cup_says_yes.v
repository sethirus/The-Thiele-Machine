(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its cup and its event as Boolean sequences on the Coq standard library
   alone and does not import the foundation chain. *)
(** What one cup can establish.

    Chapter fourteen puts Putnam's worry on the cup: on the bottom rung a yes
    is final the moment it shows up, and a no never is, since down means
    only "nothing so far".  A single cup can establish that something happened, and can
    never establish that it didn't.

    The event is whatever the machine does at each tick, and nothing about it
    is fixed here: a reader of the cup has the cup's readings and nothing
    else.  The cup starts down and turns up on the tick after the event first
    holds.  A run of readings establishes a claim when every history of the
    event that gives the same readings, up to that tick, makes the claim
    true.

      up_means_it_happened
                     the cup is up at a tick exactly when the event held at
                     some earlier tick.
      up_is_final    once up, it stays up.
      an_up_cup_establishes_it_happened
                     whenever the cup is up, its readings establish that the
                     event happened.
      a_down_cup_is_the_same_whether_it_never_happens_or_happens_next
                     whenever the cup is down, the same readings come from a
                     history where the event never holds and from one where
                     it holds on that very tick.
      no_reading_of_one_cup_establishes_it_didnt_happen
                     so at no tick, on no history, do the cup's readings
                     establish that the event didn't happen. *)

From Coq Require Import Bool Arith Lia.

(** The event's history: whether it holds at each tick. *)
Definition history := nat -> bool.

(** The cup: down at the start, and up from the tick after the event first
    holds. *)
Fixpoint cup (e : history) (t : nat) : bool :=
  match t with 0 => false | S t' => cup e t' || e t' end.

Definition happened (e : history) : Prop := exists k, e k = true.

(** Two histories give the same readings up to tick t. *)
Definition same_readings (e e' : history) (t : nat) : Prop :=
  forall k, k <= t -> cup e' k = cup e k.

Definition establishes (e : history) (t : nat) (claim : history -> Prop) : Prop :=
  forall e', same_readings e e' t -> claim e'.

Theorem up_means_it_happened : forall e t,
  cup e t = true <-> exists k, k < t /\ e k = true.
Proof.
  intros e t. induction t as [| t IH]; simpl.
  - split; [discriminate | intros [k [Hk _]]; lia].
  - rewrite orb_true_iff, IH. split.
    + intros [[k [Hk Ek]] | Et]; [exists k; split; [lia | exact Ek] | exists t; split; [lia | exact Et]].
    + intros [k [Hk Ek]]. destruct (Nat.eq_dec k t) as [-> | Hne]; [right; exact Ek |].
      left. exists k. split; [lia | exact Ek].
Qed.

Theorem up_is_final : forall e t t', cup e t = true -> t <= t' -> cup e t' = true.
Proof.
  intros e t t' H Hle. induction Hle as [| t' Hle IH]; [exact H |].
  simpl. rewrite IH. reflexivity.
Qed.

Theorem an_up_cup_establishes_it_happened : forall e t,
  cup e t = true -> establishes e t happened.
Proof.
  intros e t H e' Hs. rewrite <- (Hs t (le_n t)) in H.
  apply up_means_it_happened in H as [k [_ Ek]]. exists k. exact Ek.
Qed.

(** A cup that's down at t was down at every tick before. *)
Lemma down_was_down : forall e t k, cup e t = false -> k <= t -> cup e k = false.
Proof.
  intros e t k H Hk. destruct (cup e k) eqn:E; [| reflexivity].
  rewrite (up_is_final e k t E Hk) in H. discriminate.
Qed.

(** The history where the event never holds, and the one where it first
    holds at tick t. *)
(* SAFE: the event never holding is the history the theorem needs; it's one
   of the two a down cup can't tell apart. *)
Definition never : history := fun _ => false.
Definition first_at (t : nat) : history := fun k => Nat.eqb k t.

Lemma never_down : forall k, cup never k = false.
Proof. induction k as [| k IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma first_at_down : forall t k, k <= t -> cup (first_at t) k = false.
Proof.
  intros t k Hk. destruct (cup (first_at t) k) eqn:E; [| reflexivity].
  apply up_means_it_happened in E as [j [Hj Ej]]. unfold first_at in Ej.
  apply Nat.eqb_eq in Ej. lia.
Qed.

Theorem a_down_cup_is_the_same_whether_it_never_happens_or_happens_next : forall e t,
  cup e t = false ->
  (same_readings e never t /\ ~ happened never) /\
  (same_readings e (first_at t) t /\ first_at t t = true).
Proof.
  intros e t H. split; split.
  - intros k Hk. rewrite never_down. symmetry. exact (down_was_down e t k H Hk).
  - intros [k Ek]. discriminate Ek.
  - intros k Hk. rewrite (first_at_down t k Hk). symmetry. exact (down_was_down e t k H Hk).
  - apply Nat.eqb_refl.
Qed.

Theorem no_reading_of_one_cup_establishes_it_didnt_happen : forall e t,
  ~ establishes e t (fun e' => ~ happened e').
Proof.
  intros e t Hest. destruct (cup e t) eqn:E.
  - apply (Hest e); [intros k _; reflexivity |].
    apply up_means_it_happened in E as [k [_ Ek]]. exists k. exact Ek.
  - destruct (a_down_cup_is_the_same_whether_it_never_happens_or_happens_next e t E)
      as [_ [Hs Ht]].
    apply (Hest (first_at t) Hs). exists t. exact Ht.
Qed.

Print Assumptions up_means_it_happened.
Print Assumptions up_is_final.
Print Assumptions an_up_cup_establishes_it_happened.
Print Assumptions down_was_down.
Print Assumptions never_down.
Print Assumptions first_at_down.
Print Assumptions a_down_cup_is_the_same_whether_it_never_happens_or_happens_next.
Print Assumptions no_reading_of_one_cup_establishes_it_didnt_happen.
