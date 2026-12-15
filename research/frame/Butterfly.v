(* PROOF SCOPE: standalone algebra. This is the ring identity used by
   the butterfly calculation, independent of any execution model. *)
(* A modular inverse of two need not be supplied. The inverse of twice
   the weight already gives it, even over a ring with zero divisors. *)
From Coq Require Import Ring.

Section Butterfly.
  Context {R : Type} (zero one : R) (add mul sub : R -> R -> R) (opp : R -> R).
  Context (laws : ring_theory zero one add mul sub opp eq).
  Add Ring coefficient_ring : laws.
  Local Infix "+" := add.
  Local Infix "*" := mul.
  Local Infix "-" := sub.
  Variables w d : R.
  Hypothesis inverse : (w + w) * d = one.

  Definition forward (p : R * R) :=
    let '(a,b) := p in (a + w*b, a - w*b).
  Definition backward (p : R * R) :=
    let '(u,v) := p in ((u+v)*(w*d), (u-v)*d).

  Theorem two_sided :
    (forall p, backward (forward p) = p) /\
    (forall p, forward (backward p) = p).
  Proof.
    split; intros [a b]; unfold forward, backward; f_equal.
    all: match goal with |- ?z = ?x =>
      transitivity (x * ((w+w)*d)); [ring|rewrite inverse; ring] end.
  Qed.
End Butterfly.
