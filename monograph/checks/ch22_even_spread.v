(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** One-to-one, onto, and keeping the even spread, for a deterministic step,
    on a finite set, on the natural numbers, and on the real line.

    Coq 8.18, standard library only.  The finite and countable parts use no
    axioms; the real-line parts use only the standard real-number axioms
    (Print Assumptions at the end). *)

From Coq Require Import Reals Lra FinFun Arith ListDec Decidable.
Local Open Scope R_scope.

(** * Any set *)

(** A deterministic step keeps the even spread when every state has exactly
    one share coming in: its column of the step's table sums to one, that is,
    exactly one state steps to it. *)
Definition keeps_even {A : Type} (f : A -> A) : Prop := forall y, exists! x, f x = y.

Theorem keeps_even_iff_one_to_one_and_onto : forall (A : Type) (f : A -> A),
  keeps_even f <-> Injective f /\ Surjective f.
Proof.
  intros A f. split.
  - intro H. split.
    + intros x x' E. destruct (H (f x)) as [z [_ U]].
      rewrite <- (U x eq_refl). apply U. symmetry. exact E.
    + intro y. destruct (H y) as [x [Hx _]]. exists x. exact Hx.
  - intros [I S] y. destruct (S y) as [x Hx]. exists x. split; [exact Hx |].
    intros x' Hx'. apply I. rewrite Hx, Hx'. reflexivity.
Qed.

(** * Finitely many states: one-to-one, onto and keeping the even spread are
    one property. *)
Theorem finite_one_to_one_is_keeping_even : forall (A : Type), Finite A -> decidable_eq A ->
  forall f : A -> A, (Injective f <-> keeps_even f) /\ (Surjective f <-> keeps_even f).
Proof.
  intros A HF HD f. assert (E := Endo_Injective_Surjective HF HD f).
  rewrite keeps_even_iff_one_to_one_and_onto. split; split.
  - intro I. split; [exact I | apply E; exact I].
  - intros [I _]. exact I.
  - intro S. split; [apply E; exact S | exact S].
  - intros [_ S]. exact S.
Qed.

(** * Countably many states: the two come apart. *)
Theorem succ_one_to_one_not_onto :
  Injective S /\ ~ Surjective S /\ ~ keeps_even S.
Proof.
  split; [| split].
  - intros x y E. injection E. auto.
  - intro H. destruct (H 0%nat) as [x Hx]. discriminate.
  - intro H. apply keeps_even_iff_one_to_one_and_onto in H. destruct H as [_ H].
    destruct (H 0%nat) as [x Hx]. discriminate.
Qed.

Theorem half_onto_not_one_to_one :
  Surjective Nat.div2 /\ ~ Injective Nat.div2 /\ ~ keeps_even Nat.div2.
Proof.
  split; [| split].
  - intro y. exists (2 * y)%nat. apply Nat.div2_double.
  - intro H. assert (E : Nat.div2 0 = Nat.div2 1) by reflexivity. apply H in E. discriminate.
  - intro H. apply keeps_even_iff_one_to_one_and_onto in H. destruct H as [H _].
    assert (E : Nat.div2 0 = Nat.div2 1) by reflexivity. apply H in E. discriminate.
Qed.

(** * The real line: keeping lengths and being one-to-one are independent. *)

(** The doubling map on [0,1). *)
Definition dbl (x : R) : R := if Rlt_dec x (1/2) then 2 * x else 2 * x - 1.

Lemma dbl_stays : forall x, 0 <= x < 1 -> 0 <= dbl x < 1.
Proof. intros x Hx. unfold dbl. destruct (Rlt_dec x (1/2)); lra. Qed.

(** What lands in [a,b) came from two intervals, apart, of total length b - a. *)
Theorem dbl_preimage : forall a b x, 0 <= a -> a <= b -> b <= 1 -> 0 <= x < 1 ->
  (a <= dbl x < b <-> (a / 2 <= x < b / 2) \/ ((a + 1) / 2 <= x < (b + 1) / 2)).
Proof.
  intros a b x Ha Hab Hb Hx. unfold dbl. destruct (Rlt_dec x (1/2)) as [L | L]; split.
  - intro H. left. lra.
  - intros [H | H]; lra.
  - intro H. right. lra.
  - intros [H | H]; lra.
Qed.

Theorem dbl_preimage_apart : forall a b x, 0 <= a -> a <= b -> b <= 1 ->
  ~ ((a / 2 <= x < b / 2) /\ ((a + 1) / 2 <= x < (b + 1) / 2)).
Proof. intros a b x Ha Hab Hb [H1 H2]. lra. Qed.

Theorem dbl_preimage_length : forall a b,
  (b / 2 - a / 2) + ((b + 1) / 2 - (a + 1) / 2) = b - a.
Proof. intros a b. field. Qed.

(** And every state has two exact states landing on it. *)
Theorem dbl_two_to_one : forall y, 0 <= y < 1 ->
  0 <= y / 2 < 1 /\ 0 <= (y + 1) / 2 < 1 /\ y / 2 <> (y + 1) / 2 /\
  dbl (y / 2) = y /\ dbl ((y + 1) / 2) = y.
Proof.
  intros y Hy. split; [lra | split; [lra | split; [lra | split]]];
    unfold dbl; destruct (Rlt_dec _ (1/2)); try lra; field.
Qed.

(** One-to-one and crowding: halving sends all of [0,1) into [0,1/2). *)
Definition halve (x : R) : R := x / 2.

Theorem halve_one_to_one : forall x y, halve x = halve y -> x = y.
Proof. intros x y H. unfold halve in H. lra. Qed.

Theorem halve_crowds : forall x, 0 <= x < 1 -> 0 <= halve x < 1 / 2.
Proof. intros x Hx. unfold halve. lra. Qed.

(** On the whole line halving is onto too, and still doesn't keep lengths:
    what lands in [0,1) is [0,2). *)
Theorem halve_onto : forall y, halve (2 * y) = y.
Proof. intro y. unfold halve. field. Qed.

Theorem halve_preimage : forall x, 0 <= halve x < 1 <-> 0 <= x < 2.
Proof. intro x. unfold halve. split; intro H; lra. Qed.

(** A merge on one point: the identity, except that 0 is sent to 1/2.  It
    lands two exact states on one, and what lands in any interval differs from
    that interval at the point 0 alone, so every length is kept. *)
Definition merge_at_zero (x : R) : R := if Req_EM_T x 0 then 1 / 2 else x.

Theorem merge_at_zero_merges : merge_at_zero 0 = merge_at_zero (1 / 2) /\ 0 <> 1 / 2.
Proof.
  unfold merge_at_zero. destruct (Req_EM_T 0 0) as [_ | N]; [| exfalso; apply N; reflexivity].
  destruct (Req_EM_T (1 / 2) 0) as [E | _]; [lra | split; [reflexivity | lra]].
Qed.

Theorem merge_at_zero_preimage : forall a b x, x <> 0 ->
  (a <= merge_at_zero x < b <-> a <= x < b).
Proof.
  intros a b x Hx. unfold merge_at_zero. destruct (Req_EM_T x 0) as [E | _];
    [contradiction | tauto].
Qed.

(** * The dome: the motion that rises and stops has energy zero. *)

(** With s the time left before arrival, the rising mass is s^4/144 from the
    top, moving toward it at s^3/36, pushed at s^2/12, the root of its
    distance.  Its energy, speed squared over two less two thirds of the
    distance times its root, is zero at every moment: the merge happens on
    the zero-energy set. *)
Theorem rising_motion_has_zero_energy : forall s,
  (- (s ^ 3 / 36)) ^ 2 / 2 - 2 / 3 * (s ^ 4 / 144) * (s ^ 2 / 12) = 0.
Proof. intro s. field. Qed.

(** Arrival time from distance r on the zero-energy set: s^4/144 = r gives
    s = (144 r)^(1/4); here checked as s^4 = 144 r for s = 2 sqrt 3 r^(1/4),
    written with c = r^(1/4). *)
Theorem arrival_time : forall c, (2 * sqrt 3 * c) ^ 4 / 144 = c ^ 4.
Proof.
  intro c. assert (H : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
  replace ((2 * sqrt 3 * c) ^ 4) with (16 * (sqrt 3 * sqrt 3) * (sqrt 3 * sqrt 3) * c ^ 4) by ring.
  rewrite H. field.
Qed.

(** The mirror motion comes up the other side: -(s^4/144), pushed at -(s^2/12),
    the negative root of its distance.  It obeys q'' = sgn(q)|q|^(1/2) and also
    has energy zero; it and the rising motion arrive at the top together, at
    rest, so in one state, with no resting motion needed. *)
Theorem mirror_motion_has_zero_energy : forall s,
  (s ^ 3 / 36) ^ 2 / 2 - 2 / 3 * (s ^ 4 / 144) * (s ^ 2 / 12) = 0.
Proof. intro s. field. Qed.

Print Assumptions keeps_even_iff_one_to_one_and_onto.
Print Assumptions finite_one_to_one_is_keeping_even.
Print Assumptions succ_one_to_one_not_onto.
Print Assumptions half_onto_not_one_to_one.
Print Assumptions dbl_stays.
Print Assumptions dbl_preimage.
Print Assumptions dbl_preimage_apart.
Print Assumptions dbl_preimage_length.
Print Assumptions dbl_two_to_one.
Print Assumptions halve_one_to_one.
Print Assumptions halve_crowds.
Print Assumptions halve_onto.
Print Assumptions halve_preimage.
Print Assumptions merge_at_zero_merges.
Print Assumptions merge_at_zero_preimage.
Print Assumptions rising_motion_has_zero_energy.
Print Assumptions arrival_time.
Print Assumptions mirror_motion_has_zero_energy.
