(* Claim P19. A left inverse suffices, even on an infinite set.
   For density operators use V (U rho V) U = rho. *)
From Coq Require Import List.
Require Import ch00_free_alone.
From Kernel Require Import PermanentCertification.

Section Inverse.
  Context {X : Type} (f g : X -> X).
  Theorem undo_keeps_distinctions :
    (forall x, g (f x) = x) -> never_forgets f.
  Proof.
    intros undo x y same. rewrite <- (undo x), <- (undo y), same. reflexivity.
  Qed.
End Inverse.

Section Conjugation.
  Context {A : Type} (mul : A -> A -> A) (one U V : A).
  Hypothesis assoc : forall a b c, mul (mul a b) c = mul a (mul b c).
  Hypothesis left : forall a, mul one a = a.
  Hypothesis right : forall a, mul a one = a.
  Hypothesis vu : mul V U = one.
  Theorem unitary_distinctions :
    never_forgets (fun x => mul (mul U x) V).
  Proof.
    apply (undo_keeps_distinctions _ (fun y => mul (mul V y) U)).
    intro x. rewrite <- (assoc V (mul U x) V), <- (assoc V U x), vu, left.
    rewrite assoc, vu, right. reflexivity.
  Qed.
End Conjugation.

(* The whole can preserve a distinction even when the displayed part does not. *)
Definition swap (p : bool * bool) := (snd p, fst p).
Theorem whole_and_display : never_forgets swap /\
    fst (swap (true,false)) = fst (swap (false,false)) /\
    snd (swap (true,false)) <> snd (swap (false,false)).
Proof.
  split. apply (undo_keeps_distinctions _ swap). intros []; reflexivity.
  split; [reflexivity|discriminate].
Qed.

(* If every internal start can borrow the same outside state, a permanent
   flip on finite internal room rules out a common outside finish. *)
Theorem no_common_return {X I E : Type} (step : X -> I -> X) (cert : X -> bool)
    (all : list X) s i (whole : X * E -> X * E) (loan : E) :
    finite_states all -> permanent step cert ->
    cert s = false -> cert (step s i) = true ->
    never_forgets whole ->
    ~ exists back, forall x, whole (x, loan) = (step x i, back).
Proof.
  intros fin perm before after free [back clean].
  apply (permanent_flip_is_not_injective X I step cert all s i fin perm before after).
  intros a b equal.
  assert (e : whole (a, loan) = whole (b, loan)) by now rewrite !clean, equal.
  exact (f_equal (@fst X E) (free _ _ e)).
Qed.
