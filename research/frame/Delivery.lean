import Refill
import QuantumInfo.Finite.Entropy.SSA

noncomputable section
open Real Finset QuantumMemory SealedMemory PairTest Joined Refill
namespace Delivery

theorem clear {P : Type} [Fintype P] [DecidableEq P] (x : MState (P × Bool)) (zero : Ket Bool) :
    Sᵥₙ x - Sᵥₙ (x.traceRight.prod (MState.pure zero)) ≤ log 2 := by
  have old := Sᵥₙ_subadditivity x
  have size := Sᵥₙ_le_log_d x.traceLeft
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] at size
  have fresh := Sᵥₙ_triangle_ineq_one_way (x.traceRight.prod (MState.pure zero))
  rw [MState.traceLeft_prod_eq, MState.traceRight_prod_eq, Sᵥₙ_of_pure_zero] at fresh
  linarith

variable {n : ℕ}

abbrev Joint (n : ℕ) := MState (Safe × Wire n)

/-- Pick out the wire to be cleared. The safe has no part in the choice
    of coordinates. Allow any pure replacement, including ordinary zero. -/
def slots {k : ℕ} (e : Wire k × Bool ≃ Wire n) : (Safe × Wire k) × Bool ≃ Safe × Wire n :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) e)

inductive Work : Joint n → Joint n → ℕ → Prop where
  | idle (x) : Work x x 0
  | keep {x y r} (h : Work x y r) (c : CPTPMap (Wire n) (Wire n)) (u : c.map 1 = 1) :
      Work x (((CPTPMap.id (dIn := Safe)).prod c) y) r
  | wipe {x y} {z : Joint n} {r k} (h : Work x y r) (e : Wire k × Bool ≃ Wire n) (zero : Ket Bool)
      (a : z.relabel (slots e) =
        (y.relabel (slots e)).traceRight.prod (MState.pure zero)) : Work x z (r+1)

theorem cost {x y : Joint n} {r : ℕ} (h : Work x y r) :
    Sᵥₙ x - Sᵥₙ y ≤ r * log 2 := by
  induction h with
  | idle => simp
  | @keep y r h c u ih => linarith [local_control c u y]
  | @wipe y z r k h e zero a ih =>
    have one := clear (y.relabel (slots e)) zero
    rw [← a, Sᵥₙ_relabel,Sᵥₙ_relabel] at one
    push_cast
    linarith

variable (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (enc : CPTPMap Safe (Wire n))

def counted (r : ℕ → ℕ) (t : ℕ) :=
  ∀ j < t, Work (noisyRun p Φ (start enc) j) (run p Φ (start enc) (j+1)) (r j)

theorem total {t : ℕ} (r : ℕ → ℕ) (h : counted p Φ enc r t) :
    removed p Φ enc t ≤ (∑ j ∈ range t, r j : ℕ) * log 2 := by
  unfold removed
  rw [Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro j hj
  exact cost (h j (mem_range.mp hj))

theorem bills (Λ : CPTPMap (Wire n) Safe) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    {t : ℕ} (tp : 0 < t) (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t)
    (r : ℕ → ℕ) (h : counted p Φ enc r t) :
    (t:ℝ)*log (2*A δ (Uniform.K p)*t) ≤ Joined.slope p δ (Uniform.K p) *
      min ((t:ℝ)*(n+1)) (n+1+(∑ j ∈ range t, r j : ℕ)) := by
  have kp := (Uniform.ranges hp half).2.2.2.2
  have lp : 0 < 1-(1-2*(p:ℝ))^2 := by nlinarith
  have rate : 0 ≤ B δ (Uniform.K p) / (1-(1-2*(p:ℝ))^2) := by unfold B; positivity
  have init : 0 ≤ before p Φ enc 0 := Sᵥₙ_nonneg _
  have g := both p Φ enc t
  refine (paid p Φ enc Λ hp half dp tp endtest).trans ?_
  unfold Joined.slope
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rate
  rw [mul_min_of_nonneg _ _ (log_pos (by norm_num : (1:ℝ)<2)).le]
  have z := total p Φ enc r h
  obtain ⟨i,j⟩ := le_min_iff.mp g
  apply le_min <;> linarith

#print axioms clear
#print axioms cost
#print axioms total
#print axioms bills
end Delivery
