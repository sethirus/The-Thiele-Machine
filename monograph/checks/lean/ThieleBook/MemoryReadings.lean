import ThieleBook.MatrixReadings
import QuantumInfo.Finite.POVM
import QuantumInfo.Finite.Distance.TraceDistance

noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix

namespace QuantumMemory
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] [DecidableEq B]

/-- The success measurement of a pure target, e.g. the maximally entangled
    target for the k-bit decoding test. Its first probability is its overlap. -/
def targetRead (ψ : Ket A) : POVM Bool A where
  mats b := if b then (MState.pure ψ).M else 1 - (MState.pure ψ).M
  nonneg := by
    intro b
    cases b
    · exact sub_nonneg.mpr (MState.pure ψ).le_one
    · exact (MState.pure ψ).nonneg
  normalized := by simp

theorem target_probability (ψ : Ket A) (ρ : MState A) :
    ((targetRead ψ).measure ρ true : ℝ) = ρ.exp_val (MState.pure ψ).M := by
  exact real_inner_comm _ _

open MatrixReadings

/-- Read the sign of the Hermitian difference. -/
def signMeasurement (H : HermitianMat A ℂ) : POVM Bool A where
  mats := fun b => if b then H.cfc signWeight else H.cfc (fun x => 1-signWeight x)
  nonneg := by
    intro b
    cases b <;> apply (HermitianMat.cfc_nonneg_iff ..).mpr <;> intro i <;>
      simp [signWeight] <;> split <;> norm_num
  normalized := by
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    exact MatrixReadings.sign_complete H

theorem sign_readout (ρ σ : MState A) :
    TrDistance ρ σ = ((signMeasurement (ρ.M-σ.M)).measure ρ true : ℝ) -
                     ((signMeasurement (ρ.M-σ.M)).measure σ true : ℝ) := by
  let H := ρ.M-σ.M
  change TrDistance ρ σ = ⟪H.cfc signWeight, ρ.M⟫ - ⟪H.cfc signWeight, σ.M⟫
  rw [← inner_sub_right, real_inner_comm]
  change TrDistance ρ σ = ⟪H, H.cfc signWeight⟫
  calc
    TrDistance ρ σ = (1 / 2 : ℝ) * H.mat.traceNorm := rfl
    _ = (1 / 2 : ℝ) * ∑ i, |H.H.eigenvalues i| := by
      rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues H.H]
      congr!
    _ = _ := MatrixReadings.sign_sum H (by
      change (ρ.M - σ.M).trace = 0
      rw [HermitianMat.trace_sub, ρ.tr, σ.tr, sub_self])


/-- An impossible event stays impossible in a supported classical distribution. -/
theorem supported_event (p q : ProbDistribution Bool) (i : Bool)
    (ker : (MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker)
    (z : (q i : ℝ) = 0) : (p i : ℝ)=0 := by
  let e : EuclideanSpace ℂ Bool := WithLp.toLp 2 (Pi.single i 1)
  have member : e ∈ (MState.ofClassical q).M.ker := by
    rw [HermitianMat.mem_ker_iff_mulVec_zero, MState.coe_ofClassical, HermitianMat.diagonal_mat]
    change (Matrix.diagonal _).mulVec (Pi.single i 1) = 0
    ext j
    by_cases h : j=i <;> simp [h,z]
  have h := ((MState.ofClassical p).M.mem_ker_iff_mulVec_zero e).mp (ker member)
  rw [MState.coe_ofClassical, HermitianMat.diagonal_mat] at h
  have hi := congrFun h i
  simpa [e, Matrix.mulVec_single_one] using congrArg Complex.re hi

end QuantumMemory

/-- info: 'QuantumMemory.target_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.target_probability

/-- info: 'QuantumMemory.sign_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.sign_readout
