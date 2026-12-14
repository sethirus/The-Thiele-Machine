import SignBoth
import ReadAllowance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/- One-sided comparison at exponent one. Each zero eigenvalue
   contributes the constant zero on an open interval about one. -/
noncomputable section
open Matrix Real Filter Finset WireGauge ReadPower SignDiagonal SignCancel SignalSize
open scoped MatrixOrder ComplexOrder Topology
namespace SignSlope
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem scalar {x : ℝ} (h : 0 ≤ x) :
    HasDerivAt (fun r : ℝ => x^r) (x * log x) 1 := by
  rcases h.eq_or_lt with e|p
  · subst x
    rw [zero_mul]
    apply (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with r hr
    exact zero_rpow (ne_of_gt hr)
  · simpa [mul_comm] using (hasDerivAt_id' (1:ℝ)).const_rpow p

theorem moment {X : Mat} (h : X.PosSemidef) :
    HasDerivAt (fun r => power X r / Fintype.card n) (deficit X) 1 := by
  rw [deficit,SignDiagonal.table h.isHermitian (axesOf h.isHermitian)]
  simp only [spectral h]
  exact (HasDerivAt.fun_sum (fun i _ => scalar (h.eigenvalues_nonneg i))).div_const _

theorem unit {X : Mat} (h : X.PosSemidef) (m : avg X = 1) :
    power X 1 / Fintype.card n = 1 := by
  rw [← SignalSize.mass h] at m
  simpa [amt,WireGauge.gauge,power] using m

theorem tangent {X : Mat} (h : X.PosSemidef) (m : avg X = 1) :
    HasDerivAt (gauge X) (deficit X) 1 := by
  have d := (moment h).rpow ((hasDerivAt_const (1:ℝ) (1:ℝ)).div
    (hasDerivAt_id' (1:ℝ)) one_ne_zero) (by simpa only [unit h m] using zero_lt_one)
  simpa only [Pi.div_apply,unit h m,div_one,sub_self,rpow_zero,mul_one,log_one,
    mul_zero,add_zero] using d

theorem left {f g : ℝ → ℝ} {u v : ℝ} (df : HasDerivAt f u 1)
    (dg : HasDerivAt g v 1) (same : f 1 = g 1)
    (h : ∀ᶠ x in 𝓝[<] (1:ℝ), f x ≤ g x) : v ≤ u := by
  have a := hasDerivAt_iff_tendsto_slope.mp df
  have b := hasDerivAt_iff_tendsto_slope.mp dg
  apply le_of_tendsto_of_tendsto (b.mono_left (nhdsLT_le_nhdsNE _)) (a.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin,h] with x hx l
  rw [slope_def_field,slope_def_field,same]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right (sub_le_sub l le_rfl) (inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hx)))

end SignSlope
#print axioms SignSlope.scalar
#print axioms SignSlope.moment
#print axioms SignSlope.unit
#print axioms SignSlope.tangent
#print axioms SignSlope.left
