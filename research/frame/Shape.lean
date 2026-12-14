import Arc
import Mathlib.MeasureTheory.Function.L2Space

/- In the entropy difference the dimension terms cancel. Only the trace of the paired inverse gap remains, weighted by the integration variable. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open HermitianMat MeasureTheory Filter Bend Arc
namespace Shape
variable {A : Type*} [Fintype A] [DecidableEq A]
def cost (M : H A) (t : ℝ) := ⟪M,term M t⟫

theorem one {M : H A} (m : M.mat.PosDef) {t : ℝ} (h : 0 ≤ t) :
    cost M t = (1+t)⁻¹ * M.trace - (Fintype.card A - t * (M + t • 1)⁻¹.trace) := by
  have p := posDef_of_posDef_le m (le_add_of_nonneg_right (smul_nonneg h zero_le_one))
  have e : ⟪M+t • 1, (M+t • 1)⁻¹⟫ = (Fintype.card A : ℝ) := by
    rw [inner_eq_re_trace, mat_inv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne')]
    simp
  rw [inner_add_left, real_inner_smul_left, one_inner] at e
  rw [cost,term,inner_sub_right,real_inner_smul_right,inner_one]
  linarith

def both (M V : H A) (t : ℝ) := cost (M+V) t + cost (M-V) t - (cost M t + cost M t)

theorem gap_trace {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t : ℝ} (ht : 0 ≤ t) : both M V t = t * (gap M V t).trace := by
  rw [both,one p ht,one q ht,one (mid p q) ht]
  simp only [gap,term,trace_sub,trace_add,trace_smul]
  ring

theorem finite {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    both M (z • V) t ≤ z^2 * both M V t := by
  obtain ⟨u,v,_⟩ := even p q lo hi
  have h := trace_nonneg (sub_nonneg.mpr (local_bound p q lo hi ht))
  rw [trace_sub,trace_smul] at h
  rw [gap_trace u v ht,gap_trace p q ht,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) ht

theorem good {M : H A} (m : M.mat.PosDef) {T : ℝ} (ht : 0 ≤ T) :
    IntegrableOn (cost M) (Set.Ioc 0 T) :=
  ((ok m ht).1).const_inner M

theorem value {M : H A} (m : M.mat.PosDef) {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in Set.Ioc 0 T, cost M t) = ⟪M, M.logApprox T⟫ := by
  unfold cost logApprox
  rw [intervalIntegral.integral_of_le ht]
  exact integral_inner ((ok m ht).1) M

theorem good₂ {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {T : ℝ} (ht : 0 ≤ T) :
    IntegrableOn (both M V) (Set.Ioc 0 T) :=
  ((good p ht).add (good q ht)).sub ((good (mid p q) ht).add (good (mid p q) ht))

def more (M V : H A) :=
  ⟪M+V,(M+V).log⟫ + ⟪M-V,(M-V).log⟫ - (⟪M,M.log⟫ + ⟪M,M.log⟫)

theorem tends {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef) :
    Tendsto (fun T => ∫ t in Set.Ioc 0 T, both M V t) atTop (nhds (more M V)) := by
  have m := mid p q
  have a (X : H A) (x : X.mat.PosDef) :
      Tendsto (fun T => ⟪X,X.logApprox T⟫) atTop (nhds ⟪X,X.log⟫) :=
    tendsto_const_nhds.inner (tendsto_logApprox x)
  apply (((a _ p).add (a _ q)).sub ((a _ m).add (a _ m))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  unfold both
  have i := good m ht
  change _ = ∫ t in Set.Ioc 0 T, (cost (M+V) + cost (M-V)) t - (cost M + cost M) t
  rw [integral_sub ((good p ht).add (good q ht)) (i.add i)]
  simp only [Pi.add_apply]
  rw [integral_add (good p ht) (good q ht),
    integral_add i i,value p ht,value q ht,value m ht]

theorem dial {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    more M (z • V) ≤ z^2 * more M V := by
  obtain ⟨u,v,_⟩ := even p q lo hi
  apply le_of_tendsto_of_tendsto (tends u v) (tendsto_const_nhds.mul (tends p q))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [← integral_const_mul]
  apply MeasureTheory.integral_mono_ae (good₂ u v ht) ((good₂ p q ht).const_mul _)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t a
  exact finite p q lo hi a.1.le

#print axioms dial
end Shape
