import Shape
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/- Shift both endpoints by the same positive multiple of the identity. Continuity of x log x removes the shift even on the kernel. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace Topology
open HermitianMat Filter Bend Shape
namespace Edge
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem from_zero (M : H A) :
    Tendsto (fun t : ℝ => ⟪M+t • 1,(M+t • 1).log⟫) (𝓝[>] 0) (𝓝 ⟪M,M.log⟫) := by
  have e (t : ℝ) : ⟪M+t • 1,(M+t • 1).log⟫ =
      ∑ i, (M.H.eigenvalues i+t)*Real.log (M.H.eigenvalues i+t) := by
    let f := fun x : ℝ => x+t
    have u : M + t • 1 = M.cfc f := by unfold f; rw [cfc_add_apply,cfc_id',HermitianMat.cfc_const]
    rw [inner_eq_re_trace,u,HermitianMat.log,← cfc_comp_apply,← mat_cfc_mul_apply,
      ← trace_eq_re_trace, trace_cfc_eq]
  have h : Continuous (fun t : ℝ => ⟪M+t • 1,(M+t • 1).log⟫) := by
    simp only [e]
    apply continuous_finset_sum; intro i _; exact Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem through (M V : H A) :
    Tendsto (fun t : ℝ => more (M+t • 1) V) (𝓝[>] 0) (𝓝 (more M V)) := by
  have a := from_zero M
  apply (((from_zero (M+V)).add (from_zero (M-V))).sub (a.add a)).congr'
  filter_upwards with t
  rw [add_right_comm M V,sub_add_eq_add_sub]
  rfl

theorem dial {M V : H A} (p : 0 ≤ M+V) (q : 0 ≤ M-V)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    more M (z • V) ≤ z^2 * more M V := by
  apply le_of_tendsto_of_tendsto (through M (z • V)) (tendsto_const_nhds.mul (through M V))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have a : (t • (1 : H A)).mat.PosDef := by
    rw [mat_smul,mat_one]
    exact Matrix.PosDef.one.smul ht
  apply Shape.dial _ _ lo hi
  · rw [add_right_comm M]
    exact posDef_of_posDef_le a (le_add_of_nonneg_left p)
  · rw [← sub_add_eq_add_sub]
    exact posDef_of_posDef_le a (le_add_of_nonneg_left q)

#print axioms dial
end Edge
