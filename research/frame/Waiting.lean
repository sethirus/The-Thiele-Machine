import Bank

/- Trace only the spent wires. The unused ones are still visible here.
   Nothing requires the spent part to be independent of the answer. -/
noncomputable section
open Vote SealedMemory QuantumMemory Finset
namespace Waiting
variable {n q r N : ℕ} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

def quiet (q : ℕ) : Wire q := fun _ => false

def slot (h : n+q+r=N) : (Wire n × Wire q) × Wire r ≃ Wire N :=
  ((Equiv.prodCongr (Bank.splitAt n q).symm (Equiv.refl _)).trans
    (Bank.splitAt (n+q) r).symm).trans (Equiv.cast (congrArg Wire h))

def rest (h : n+q+r=N) (ρ : MState (R × Wire N))
    (i j : R) (x y : Wire n) (a b : Wire q) : ℂ :=
  ∑ z : Wire r, ρ.m (i,slot h ((x,a),z)) (j,slot h ((y,b),z))

def ready (h : n+q+r=N) (ρ : MState (R × Wire N)) (x : MState (R × Wire n)) :=
  ∀ i j u v a b, rest h ρ i j u v a b =
    if a = quiet q ∧ b = quiet q then x.m (i,u) (j,v) else 0

def factor (p : ℝ) (x y : Wire n) :=
  ∏ i, if x i = y i then (1:ℝ) else 1-2*p

theorem split (p : ℝ) (x y : Wire n) (a b : Wire q) :
    factor p ((Bank.splitAt n q).symm (x,a)) ((Bank.splitAt n q).symm (y,b)) =
      factor p x y * factor p a b := by
  unfold factor
  rw [Fin.prod_univ_add]
  simp [Bank.splitAt,Fin.append_left,Fin.append_right]

theorem separate (h : n+q+r=N) (p : ℝ) (x y : Wire n) (a b : Wire q) (z : Wire r) :
    factor p (slot h ((x,a),z)) (slot h ((y,b),z)) =
      factor p x y * factor p a b := by
  subst N
  change factor p ((Bank.splitAt (n+q) r).symm (_,z)) ((Bank.splitAt (n+q) r).symm (_,z)) = _
  rw [split, split]
  simp [factor]

def tick (p : Prob) (ρ : MState (R × Wire n)) :=
  ((CPTPMap.id (dIn := R)).prod (boxNoise p (List.finRange n))) ρ

theorem cell (p : Prob) (ρ : MState (R × Wire n)) (i j : R) (x y : Wire n) :
    (tick p ρ).m (i,x) (j,y) = (factor p x y : ℂ)*ρ.m (i,x) (j,y) := by
  rw [tick,Vote.layer,Vote.mixture]
  rfl

theorem noise (p : Prob) {h : n+q+r=N} {ρ : MState (R × Wire N)} {x : MState (R × Wire n)}
    (ok : ready h ρ x) : ready h (tick p ρ) (tick p x) := by
  intro i j u v a b
  unfold rest
  simp_rw [cell, separate, ← mul_sum]
  rw [← rest,ok]
  split
  · next e =>
      rw [e.1,e.2]
      simp [factor]
  · simp

#print axioms separate
#print axioms noise
end Waiting
