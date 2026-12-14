import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Function

/- The change of variable r=(1-t)/t puts the logarithm integral on
   [0,1]. Compare on the open interval, integrate through both ends. -/
noncomputable section
open intervalIntegral MeasureTheory
namespace LogGain

def slope (x t : ℝ) := (x - 1) / (1 - t + t*x)

lemma denom {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < 1 - t + t*x := by
  rcases ht with ⟨h,k⟩
  rcases h.eq_or_lt with e|e
  · subst t; simp
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr k) (mul_pos e hx)

lemma continuous {x : ℝ} (hx : 0 < x) :
    ContinuousOn (slope x) (Set.Icc 0 1) := by
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  exact fun t ht => (denom hx ht).ne'

theorem log_integral {x : ℝ} (hx : 0 < x) : (∫ t in (0:ℝ)..1, slope x t) = Real.log x := by
  have d : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u => Real.log (1-u+u*x)) (slope x t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have h := (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const x)).log
      (denom hx ht).ne'
    simpa [slope, sub_eq_add_neg, add_comm] using h
  rw [integral_eq_sub_of_hasDerivAt d
    ((continuous hx).intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem change {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    t^2 * slope x t = t - 1 / (x + (1-t)/t) := by
  have d := denom hx (Set.Ioo_subset_Icc_self ht)
  have h := ht.1
  have e : x + (1-t)/t = (1-t+t*x)/t := by field_simp; ring
  rw [e, div_div_eq_mul_div]
  unfold slope
  field_simp
  ring

variable {ι : Type} [Fintype ι]
def total (w x : ι → ℝ) (t : ℝ) := ∑ i, w i * slope (x i) t

theorem integrable (w x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    IntervalIntegrable (total w x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul (continuous (hx i)))

theorem integrate (w x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    (∫ t in (0:ℝ)..1, total w x t) = ∑ i, w i * Real.log (x i) := by
  unfold total
  rw [integral_finset_sum (f := fun i t => w i * slope (x i) t)
    (fun i _ => ((continuous (hx i)).intervalIntegrable_of_Icc zero_le_one).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, log_integral (hx i)]

theorem expand (w x : ι → ℝ) (hx : ∀ i, 0 < x i) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    t^2 * total w x t = t * (∑ i, w i) - ∑ i, w i / (x i + (1-t)/t) := by
  simp only [total, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, change (hx i) ht]
  ring

#print axioms log_integral
#print axioms change
#print axioms integrable
#print axioms integrate
#print axioms expand
end LogGain
