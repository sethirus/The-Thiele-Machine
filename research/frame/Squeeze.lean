import Secant
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open scoped ComplexOrder RealInnerProductSpace Topology
open HermitianMat Bend Arc Secant Filter
namespace Squeeze
variable {A : Type*} [Fintype A] [DecidableEq A] {M V R : H A}

/-- A reader unchanged by reflection sees no linear term. -/
def paired (R M V : H A) (z : ℝ) :=
  ⟪R,(M+z • V).log⟫ = ⟪R,(M-z • V).log⟫

theorem blind {t : ℝ} (a : paired R M V t) : ⟪R,L M V t⟫ = 0 := by
  rw [L,real_inner_smul_right,inner_sub_right,a,sub_self,mul_zero]

theorem price {t z : ℝ} (a : paired R M V t) :
    ⟪R,debt M V t z⟫ = ⟪R,M.log⟫ - ⟪R,(M+z • V).log⟫ := by
  rw [debt,inner_sub_right,inner_add_right,real_inner_smul_right,blind a,mul_zero,add_zero]

theorem small (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    (r : 0 ≤ R) {t z s : ℝ} (at' : paired R M V t) (az : paired R M V z) (as' : paired R M V s)
    (hs : 0 < s) (hi : s ≤ 1) (hz : 0 ≤ z) (h : z ≤ s) :
    s^2*⟪R,debt M V t z⟫ ≤ z^2*⟪R,debt M V t s⟫ := by
  obtain ⟨u,v,_⟩ := even p q hs.le hi
  have e := arc u v (div_nonneg hz hs.le) ((div_le_one hs).mpr h)
  rw [smul_smul,div_mul_cancel₀ _ hs.ne'] at e
  have f := HermitianMat.inner_mono r e
  unfold paired at az as'
  simp only [real_inner_smul_right,inner_sub_right,inner_add_right, az,as',div_pow] at f
  rw [price at',price at',az,as']
  have g := mul_le_mul_of_nonneg_left f (sq_nonneg s)
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')] at g
  linarith

def b (s t : ℝ) := s*(1-t)⁻¹ - Real.log (1-s)

/-- No convergence of the matrices is required. Pass to the limit only in the price. -/
theorem exact_price {s g u c D target : ℝ} (hu : 0 < u)
    (bound : ∀ t : ℝ, 0 < t → t ≤ u →
      target ≤ D + (4*s^2+b s t)/g*c) :
    target ≤ D + (4*s^2+(s-Real.log (1-s)))/g*c := by
  have cont : ContinuousAt (fun t => D + (4*s^2+b s t)/g*c) 0 := by
    unfold b
    simp only [div_eq_mul_inv]
    fun_prop (disch := norm_num)
  have h : target ≤ D + (4*s^2+b s 0)/g*c := by
    apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hu)] with t ht h
    exact bound t ht (le_of_lt h)
  simpa [b] using h
#print axioms small
#print axioms exact_price
end Squeeze
