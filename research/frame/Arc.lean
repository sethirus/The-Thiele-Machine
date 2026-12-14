import Bend

/- Integrate the inverse inequality on a common finite interval, then pass to the matrix log. -/
noncomputable section
open scoped ComplexOrder
open HermitianMat MeasureTheory Filter
namespace Arc
open Bend
variable {A : Type*} [Fintype A] [DecidableEq A]

def term (M : H A) (t : ℝ) := (1+t)⁻¹ • (1 : H A) - (M+t • 1)⁻¹

theorem ok {M : H A} (m : M.mat.PosDef) {T : ℝ} (ht : 0 ≤ T) :
    IntervalIntegrable (term M) volume 0 T := by
  have c : ContinuousOn (fun t : ℝ => (1+t)⁻¹ • (1 : H A)) (Set.Icc 0 T) := by
    intro t h
    apply ContinuousAt.continuousWithinAt
    have : 1+t ≠ 0 := by linarith [h.1]
    exact ((continuousAt_const.add continuousAt_id).inv₀ this).smul continuousAt_const
  exact (c.intervalIntegrable_of_Icc ht).sub (integrable_inv_shift m T ht)

def gap (M V : H A) (t : ℝ) :=
    term M t + term M t - (term (M+V) t + term (M-V) t)

theorem mid {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef) : M.mat.PosDef := by
  simpa using (even p q (le_refl (0:ℝ)) zero_le_one).1

theorem legal {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {T : ℝ} (ht : 0 ≤ T) : IntervalIntegrable (gap M V) volume 0 T :=
  ((ok (mid p q) ht).add (ok (mid p q) ht)).sub ((ok p ht).add (ok q ht))

theorem value {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in (0)..T, gap M V t) =
      M.logApprox T + M.logApprox T - ((M+V).logApprox T + (M-V).logApprox T) := by
  have a := ok (mid p q) ht
  unfold gap
  rw [intervalIntegral.integral_sub (a.add a) ((ok p ht).add (ok q ht)),
    intervalIntegral.integral_add a a,intervalIntegral.integral_add (ok p ht) (ok q ht)]
  rfl

theorem local_bound {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    gap M (z • V) t ≤ z^2 • gap M V t := by
  have e (W : H A) : gap M W t =
      (M+t • 1 + W)⁻¹ + (M+t • 1 - W)⁻¹ - ((M+t • 1)⁻¹+(M+t • 1)⁻¹) := by
    unfold gap term
    rw [add_right_comm M W, sub_add_eq_add_sub]
    abel_nf
  rw [e,e]
  have d : 0 ≤ t • (1 : H A) := smul_nonneg ht zero_le_one
  exact Bend.scale (posDef_of_posDef_le p (by rw [add_right_comm]; exact le_add_of_nonneg_right d))
    (posDef_of_posDef_le q (by rw [← sub_add_eq_add_sub]; exact le_add_of_nonneg_right d)) lo hi

theorem arc {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    M.log + M.log - ((M+z • V).log + (M-z • V).log) ≤
      z^2 • (M.log + M.log - ((M+V).log + (M-V).log)) := by
  obtain ⟨u,v,_⟩ := even p q lo hi
  have m := tendsto_logApprox (mid p q)
  apply le_of_tendsto_of_tendsto
    ((m.add m).sub ((tendsto_logApprox u).add (tendsto_logApprox v)))
    (tendsto_const_nhds.smul ((m.add m).sub ((tendsto_logApprox p).add (tendsto_logApprox q))))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  rw [← value u v ht, ← value p q ht, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply MeasureTheory.integral_mono_ae
  · exact (legal u v ht).1
  · exact ((legal p q ht).smul (z^2)).1
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t a
  exact local_bound p q lo hi a.1.le

#print axioms arc
end Arc
