import ForwardDial

/- A moving power contributes a derivative even when the individual
   eigenvalues are only continuous. Subtract at the same snapshot. -/
noncomputable section
open Real Filter Topology Crossing
namespace PowerShift
variable {v z : ℝ → ℝ} {t a : ℝ}

theorem product (d : HasDerivAt v a t) (c : ContinuousAt z t) (h : v t = 0) :
    HasDerivAt (fun r => v r * z r) (a * z t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (d.tendsto_slope.mul (c.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  exact Eventually.of_forall fun r => by simp [slope_def_field, h]; ring

theorem shift (d : HasDerivAt v a t) (c : ContinuousAt z t) :
    HasDerivAt (fun r => exp (v r * z r) - exp (v t * z r))
      (a * (exp (v t * z t) * z t)) t := by
  have h := product (d.sub_const (v t)) c (sub_self _)
  have hd := h.exp.sub_const 1
  simp only [sub_self, zero_mul, exp_zero, one_mul] at hd
  have cexp : ContinuousAt (fun r => exp (v t * z r)) t := by fun_prop
  have b := product hd cexp (by simp)
  convert b using 1
  · funext r
    simp only [sub_mul, exp_sub]
    field_simp
  · ring

variable {ι : Type} [Fintype ι] {x : ℝ → ι → ℝ}

theorem moving (d : HasDerivAt v a t) (c : ∀ i, ContinuousAt (fun r => x r i) t)
    (hp : ∀ i, 0 < x t i) :
    HasDerivAt (fun r => moment (v r) (x r) - moment (v t) (x r))
      (a * tilt (v t) (x t)) t := by
  simp only [moment, tilt, ← sub_div, ← Finset.sum_sub_distrib, ← mul_div_assoc, Finset.mul_sum]
  exact (HasDerivAt.fun_sum fun i _ => shift d ((c i).log (hp i).ne')).div_const _

end PowerShift
#print axioms PowerShift.product
#print axioms PowerShift.shift
#print axioms PowerShift.moving
