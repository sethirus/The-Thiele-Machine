(* SCOPE NOTE: standalone proof scope. These are finite sum inequalities for
   arbitrary lists, independent of any reading or price. OutsideRoom.lean
   constructs the corresponding sheets from the instruction table. The
   consequence for a rising Thiele reading is proved in ButtonLaw.v. *)
(* Discrete interface shared by the dimension, entropy and rate proofs.
   An incoming list has one entry per predecessor. This layer makes no
   assumption of identical ticket counts on different instructions. *)
From Coq Require Import List Arith Lia.
Import ListNotations.

Section Sheets.
Context {S I : Type}.
Variable incoming : I -> S -> list S.
Variable blank : S -> nat.
Fixpoint total (r : S -> nat) (xs : list S) :=
  match xs with
  | [] => 0
  | x :: rest => r x + total r rest
  end.
Lemma totals (r u : S -> nat) (b : nat) (h : forall x, r x <= b * u x) xs :
 total r xs <= b * total u xs.
Proof. induction xs as [|x xs ih]; simpl; [lia|]. specialize (h x). nia. Qed.

(* A next row covers the previous row and each incoming pile. *)
Definition covers (k : I -> nat) (r u : S -> nat) :=
 (forall y, r y <= u y) /\
 (forall a y, total r (incoming a y) <= u y * k a).
Definition sheets (k : I -> nat) (p : nat -> S -> nat) :=
 (forall x, p 0 x = blank x) /\
 (forall t, covers k (p t) (p (Datatypes.S t))) /\
 (forall t u, covers k (p t) u -> forall y, p (Datatypes.S t) y <= u y).

Theorem sheet_floor k p (s : sheets k p) T (d : nat -> S -> nat)
 (base : forall y, blank y <= d 0 y)
 (step : forall t, t < T -> covers k (d t) (d (Datatypes.S t))) :
 forall t, t <= T -> forall y, p t y <= d t y.
Proof.
 destruct s as [init [more least]].
 induction t as [|t ih]; intros ht y.
 - rewrite init; apply base.
 - specialize (ih ltac:(lia)).
   destruct (step t ht) as [old edge].
   apply least;split.
   + intros z; specialize (ih z);specialize (old z);lia.
   + intros a z. specialize (edge a z).
     pose proof (totals (p t) (d t) 1 ltac:(intro x; specialize (ih x);lia) (incoming a z)).
     lia.
Qed.

Theorem hat_floor (m W T : nat) p (s : sheets (fun _ => m) p)
 (d : nat -> S -> nat) (base : forall y, blank y <= d 0 y)
 (step : forall t, t < T -> covers (fun _ => m) (d t) (d (Datatypes.S t)))
 (wheel : forall y, d T y <= W) : forall y, p T y <= W.
Proof.
 intro y; eapply Nat.le_trans; [apply (sheet_floor _ _ s T d base step T (le_n T))|apply wheel].
Qed.

Theorem bounded_sheet k p (s : sheets k p) (u : S -> nat)
 (base : forall y, blank y <= u y)
 (cap : forall a y, total u (incoming a y) <= u y * k a) :
 forall t y, p t y <= u y.
Proof.
 intros t y; apply (sheet_floor _ _ s t (fun _ => u) base);[|lia].
 intros; split;auto.
Qed.

Theorem stable_row k p (s : sheets k p) t
 (same : forall y, p (Datatypes.S t) y = p t y) :
 forall j y, p (t+j) y = p t y.
Proof.
 destruct s as [init [more least]].
 induction j as [|j ih];intro y.
 - now rewrite Nat.add_0_r.
 - rewrite Nat.add_succ_r. apply Nat.le_antisymm.
   + apply least;split; [intro z;rewrite ih;lia|].
     intros a z. pose proof (proj2 (more t) a z) as e; rewrite same in e.
     pose proof (totals (p (t+j)) (p t) 1 ltac:(intro x; rewrite ih;lia) (incoming a z)).
     lia.
   + rewrite <- (ih y) at 1. apply (proj1 (more _)).
Qed.

Theorem scale_floor (K : nat) (pos : 0 < K) k p q
 (a : sheets k p) (b : sheets (fun i => K * k i) q) :
 forall t y, p t y <= K^t * q t y.
Proof.
 destruct b as [init [more least]].
 intro t. apply (sheet_floor _ _ a t (fun i x => K^i * q i x)).
 - intro y;simpl; rewrite init;lia.
 - intros i _; destruct (more i) as [old edge];split.
   + intro y. apply Nat.mul_le_mono;[rewrite Nat.pow_succ_r';nia|apply old].
   + intros j y. specialize (edge j y).
     pose proof (totals (fun x => K^i*q i x) (q i) (K^i)
         ltac:(intro x;apply Nat.le_refl) (incoming j y)).
     eapply Nat.le_trans;[exact H|]. eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact edge|]. rewrite Nat.pow_succ_r'. apply Nat.eq_le_incl;ring.
 - lia.
Qed.
(* A marked edge x -> y on button a, with a second predecessor z
   reachable from y, adds the whole count at x once per return trip. *)
Section Walk.
Variable p : nat -> S -> nat.
Hypothesis one : sheets (fun _ => 1) p.

Lemma one_term (t : nat) xs x : In x xs -> p t x <= total (p t) xs.
Proof.
 induction xs as [|u xs ih]; simpl; [tauto|].
 intros [-> | h]; [lia | specialize (ih h); lia].
Qed.

Lemma two_terms (t : nat) xs x z :
 x <> z -> In x xs -> In z xs -> p t x + p t z <= total (p t) xs.
Proof.
 induction xs as [|u xs ih]; simpl; [tauto|].
 intros ne [ex | hx] [ez | hz].
 - congruence.
 - subst u. pose proof (one_term t xs z hz). lia.
 - subst u. pose proof (one_term t xs x hx). lia.
 - specialize (ih ne hx hz). lia.
Qed.

Inductive route : S -> S -> nat -> Prop :=
 | here : forall x, route x x 0
 | press : forall x y z n a, route x y n -> In y (incoming a z) ->
                               route x z (Datatypes.S n).

Lemma carry x z n : route x z n -> forall t, p t x <= p (t+n) z.
Proof.
 induction 1 as [x|x y z n a path ih edge]; intro t.
 - rewrite Nat.add_0_r. lia.
 - rewrite Nat.add_succ_r.
   pose proof (one_term (t+n) _ y edge).
   pose proof (proj2 (proj1 (proj2 one) (t+n)) a z).
   specialize (ih t). cbn beta in H0. lia.
Qed.

Theorem marked_lap x y z a n (ne : x <> z)
 (hx : In x (incoming a y)) (hz : In z (incoming a y)) (back : route y z n) :
 forall t, p t y + p t x <= p (t + Datatypes.S n) y.
Proof.
 intro t. rewrite Nat.add_succ_r.
 pose proof (two_terms (t+n) _ _ _ ne hx hz).
 pose proof (carry _ _ _ back t).
 pose proof (proj2 (proj1 (proj2 one) (t+n)) a y). cbn beta in H1.
 assert (h : forall j, p t x <= p (t+j) x).
 { induction j; [rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r. pose proof (proj1 (proj1 (proj2 one) (t+j)) x). lia. }
 specialize (h n). lia.
Qed.
End Walk.
End Sheets.
Print Assumptions sheet_floor.
Print Assumptions hat_floor.
Print Assumptions bounded_sheet.
Print Assumptions stable_row.
Print Assumptions scale_floor.
Print Assumptions marked_lap.
