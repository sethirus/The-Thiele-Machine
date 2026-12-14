import QuantumInfo.ForMathlib.HermitianMat.Proj
import QuantumInfo.ForMathlib.HermitianMat.Inner

noncomputable section
open scoped RealInnerProductSpace Matrix ComplexOrder
namespace Spill
open HermitianMat

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

abbrev H (A : Type*) := HermitianMat A ℂ
def test (X : H A) : H A := X.cfc (fun t => if t < 0 then 1 else 0)

theorem effects (X : H A) : 0 ≤ test X ∧ 0 ≤ 1 - test X := by
  constructor
  · rw [test, HermitianMat.cfc_nonneg_iff]
    intro i
    split <;> simp
  · have e : (1 : H A) = X.cfc (fun _ => 1) := by rw [HermitianMat.cfc_const]; simp
    rw [test, e, ← cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    split <;> simp

theorem negative (X : H A) : ⟪X, test X⟫ = -X⁻.trace := by
  rw [test, inner_eq_re_trace, trace_mul_cfc, negPart_eq_cfc_lt, trace_cfc_eq, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

/-- Positive trace preserving maps need not preserve the sign decomposition. -/
structure Transfer (A B : Type*) [Fintype A] [Fintype B] where
  act : H A →ₗ[ℝ] H B
  pos : ∀ X, 0 ≤ X → 0 ≤ act X
  keep : ∀ X, (act X).trace = X.trace

def wrong (N : Transfer A B) (P : H B) (U V : H A) :=
  ⟪N.act U, P⟫ + ⟪N.act V, 1-P⟫

theorem balance (N : Transfer A B) (P : H B) (X : H A) :
    wrong N P X⁺ X⁻ = X⁻.trace + ⟪N.act X, P⟫ := by
  have d : N.act X⁺ - N.act X⁻ = N.act X := by rw [← map_sub, HermitianMat.posPart_add_negPart]
  unfold wrong
  rw [inner_sub_right, inner_one, N.keep, ← d, inner_sub_left]
  ring

theorem loss (N : Transfer A B) (X : H A) :
    wrong N (test (N.act X)) X⁺ X⁻ = X⁻.trace - (N.act X)⁻.trace := by
  rw [balance, negative, sub_eq_add_neg]

theorem monotone (N : Transfer A B) (X : H A) :
    (N.act X)⁻.trace ≤ X⁻.trace := by
  obtain ⟨p, q⟩ := effects (N.act X)
  rw [← sub_nonneg, ← loss]
  exact add_nonneg (inner_ge_zero (N.pos _ X.posPart_nonneg) p)
    (inner_ge_zero (N.pos _ X.negPart_nonneg) q)

omit [DecidableEq A] in
theorem bounded (N : Transfer A B) {P : H B} (hp : 0 ≤ P) (hq : 0 ≤ 1-P)
    {U V : H A} (u : 0 ≤ U) (v : 0 ≤ V) :
    0 ≤ wrong N P U V ∧ wrong N P U V ≤ U.trace + V.trace := by
  constructor
  · exact add_nonneg (inner_ge_zero (N.pos _ u) hp) (inner_ge_zero (N.pos _ v) hq)
  have a := inner_ge_zero (N.pos _ u) hq
  have b := inner_ge_zero (N.pos _ v) hp
  rw [inner_sub_right, inner_one, N.keep] at a
  rw [wrong, inner_sub_right, inner_one, N.keep]
  linarith

/-- Equation (5) and the same projection under a wash. The two truncations
    need not commute with one another or with the effects. -/
theorem retained (N E : Transfer A B) (X U V : H A) {δ : ℝ}
    (m : δ ≤ X⁻.trace) (wash : 0 ≤ E.act X)
    (u : U ≤ X⁺) (v : V ≤ X⁻)
    (lost : (X⁺-U).trace + (X⁻-V).trace ≤ δ/2) :
    let P := test (N.act X)
    δ/2 ≤ wrong E P U V ∧ wrong N P U V ≤ X⁻.trace - (N.act X)⁻.trace := by
  intro P
  obtain ⟨hp, hq⟩ := effects (N.act X)
  have diff (F : Transfer A B) :
      wrong F P (X⁺-U) (X⁻-V) = wrong F P X⁺ X⁻ - wrong F P U V := by
    simp only [wrong, map_sub, inner_sub_left]
    ring
  constructor
  · have h := (bounded E hp hq (sub_nonneg.mpr u) (sub_nonneg.mpr v)).2
    change wrong E P _ _ ≤ _ at h
    rw [diff, balance] at h
    have z : 0 ≤ ⟪E.act X, P⟫ := inner_ge_zero wash hp
    linarith
  · have h := (bounded N hp hq (sub_nonneg.mpr u) (sub_nonneg.mpr v)).1
    change 0 ≤ wrong N P _ _ at h
    rw [diff] at h
    rw [← loss]
    exact sub_nonneg.mp h

/-- At readout the partially transposed Bell projector has spectrum
    bounded by ±1/2. This deduction needs only those two order bounds. -/
theorem advantage (X Q : H A) (one : X.trace = 1)
    (upper : Q ≤ (1/2 : ℝ) • (1 : H A)) (lower : -(1/2 : ℝ) • (1 : H A) ≤ Q)
    {δ : ℝ} (target : 1/2 + δ ≤ ⟪Q, X⟫) : δ ≤ X⁻.trace := by
  have a := inner_ge_zero (sub_nonneg.mpr upper) X.posPart_nonneg
  have b := inner_ge_zero (sub_nonneg.mpr lower) X.negPart_nonneg
  rw [inner_sub_left, real_inner_smul_left, one_inner] at a b
  have t : X⁺.trace - X⁻.trace = 1 := by
    rw [← trace_sub, HermitianMat.posPart_add_negPart, one]
  have e : ⟪Q, X⁺⟫ - ⟪Q, X⁻⟫ = ⟪Q, X⟫ := by
    rw [← inner_sub_right, HermitianMat.posPart_add_negPart]
  linarith

#print axioms effects
#print axioms negative
#print axioms balance
#print axioms loss
#print axioms monotone
#print axioms bounded
#print axioms retained
#print axioms advantage
end Spill
