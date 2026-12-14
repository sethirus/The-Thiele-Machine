import FreeCorner
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.CStarAlgebra.Matrix

/- Trace of Z log Z, where Z is the Gram matrix. No logarithm
   of a singular matrix is needed. -/
noncomputable section
open Matrix ShiftedGain CornerAxes SignGain
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace ContinuousGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def term (x : ℝ) := x * Real.log x
def total (X : Mat) := (cfc term (Xᴴ * X)).trace.re

lemma cont : Continuous (total : Mat → ℝ) := by
  letI : CStarAlgebra Mat := {}
  have m : Continuous (fun X : Mat => Xᴴ * X) :=
    continuous_id.matrix_conjTranspose.mul continuous_id
  have k : Continuous (fun X : Mat => cfc term (Xᴴ * X)) :=
    m.cfc_of_mem_nhdsSet (s := Set.univ) term Filter.univ_mem
      (fun X => (posSemidef_conjTranspose_mul_self X).isHermitian)
      Real.continuous_mul_log.continuousOn
  exact Complex.continuous_re.comp k.matrix_trace

lemma scalar : term ∘ (fun x : ℝ => x^2) = TaylorGain.g := by
  funext x
  simp only [Function.comp_apply, term, TaylorGain.g, Real.log_pow]
  push_cast
  ring

lemma agrees {X : Mat} (h : X.PosDef) : total X = G h := by
  have a : IsSelfAdjoint X := h.isHermitian
  have k := cfc_comp term (fun x : ℝ => x^2) X a Real.continuous_mul_log.continuousOn
  rw [scalar, cfc_pow (fun x : ℝ => x) 2 X (ha := a), cfc_id' ℝ X a] at k
  rw [total, h.isHermitian.eq, ← pow_two, ← k, h.isHermitian.cfc_eq]
  rfl

theorem singular_values (C : Mat) : total C = ∑ i, BlockGain.g (sv C i) := by
  have h := posSemidef_conjTranspose_mul_self C
  rw [total, h.isHermitian.cfc_eq, Matrix.IsHermitian.cfc]
  have tr := AxesGain.trace_axes h.isHermitian.eigenvectorUnitary
    (Unitary.conjStarAlgAut ℂ Mat h.isHermitian.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ term ∘ h.isHermitian.eigenvalues)))
  rw [AxesGain.axes, StarAlgEquiv.symm_apply_apply] at tr
  rw [← tr, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [BlockGain.g, sv, Real.sq_sqrt (h.eigenvalues_nonneg i), term]

end ContinuousGain
#print axioms ContinuousGain.cont
#print axioms ContinuousGain.agrees
#print axioms ContinuousGain.singular_values
