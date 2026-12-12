import QuantumInfo.ForMathlib.HermitianMat.CFC
import QuantumInfo.ForMathlib.HermitianMat.Inner
import QuantumInfo.ForMathlib.HermitianMat.LogExp
import ClassicalInfo.Distribution
noncomputable section
open scoped Matrix RealInnerProductSpace BigOperators
namespace MatrixReadings
variable {A : Type*} [Fintype A] [DecidableEq A]
/-- The indicator of the nonnegative spectral subspace. -/
def signWeight (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- On a traceless Hermitian difference the positive part has half the trace norm. -/
theorem sign_sum (H : HermitianMat A ℂ) (hz : H.trace = 0) :
    (1/2:ℝ) * ∑ i, |H.H.eigenvalues i| = ⟪H, H.cfc signWeight⟫ := by
  rw [HermitianMat.inner_eq_re_trace, H.trace_mul_cfc]
  have zero : ∑ i, H.H.eigenvalues i = 0 := H.sum_eigenvalues_eq_trace.trans hz
  have e : ∑ i, |H.H.eigenvalues i| =
        2 * ∑ i, H.H.eigenvalues i * signWeight (H.H.eigenvalues i) - ∑ i, H.H.eigenvalues i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold signWeight
    split <;> rename_i h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  rw [e,zero]
  simp

theorem sign_complete (H : HermitianMat A ℂ) :
    H.cfc signWeight + H.cfc (fun x => 1-signWeight x) = 1 := by
  rw [← HermitianMat.cfc_add_apply]
  convert H.cfc_const 1 using 1 <;> simp

/-- The matrix logarithm gives the classical entropy expression on diagonal states. -/
theorem diag_inner (p q : ProbDistribution A) :
    ⟪HermitianMat.diagonal ℂ (fun i => (p i : ℝ)),
      (HermitianMat.diagonal ℂ (fun i => (p i : ℝ))).log -
      (HermitianMat.diagonal ℂ (fun i => (q i : ℝ))).log⟫ =
    ∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (q i)) := by
  simp only [HermitianMat.log, HermitianMat.cfc_diagonal, ← HermitianMat.diagonal_sub,
      HermitianMat.inner_eq_re_trace, HermitianMat.diagonal_mat,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Function.comp_def]

theorem uniform_log (H : HermitianMat A ℂ)
    (hd : H = HermitianMat.diagonal ℂ (fun _ => 1 / Fintype.card A)) :
    H.log = Real.log (1 / Fintype.card A) • 1 := by
  rw [HermitianMat.log, hd, HermitianMat.cfc_diagonal]
  rw [← HermitianMat.diagonal_one (𝕜 := ℂ), ← HermitianMat.diagonal_mul]
  congr 1
  funext i
  simp

end MatrixReadings

/-- info: 'MatrixReadings.sign_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixReadings.sign_sum

/-- info: 'MatrixReadings.sign_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixReadings.sign_complete

/-- info: 'MatrixReadings.diag_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixReadings.diag_inner

/-- info: 'MatrixReadings.uniform_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixReadings.uniform_log
