import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- The limit in input width comes first. Here x is the noise parameter 1-q².
   No interchange of the two limits is needed. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace WeakRate

def term (a : ℝ) (n : ℕ) := a^(n+1) / (1-a^(n+1))
def rate (a : ℝ) := ∑' n, term a n

variable {a : ℝ}

theorem bounds (lo : 0 < a) (hi : a < 1) :
    -log (1-a) ≤ (1-a)*rate a ∧ (1-a)*rate a ≤ a*(1-log (1-a)) := by
  have ok (n : ℕ) : 0 < 1-a^(n+1) :=
    sub_pos.mpr ((pow_le_pow_of_le_one lo.le hi.le (show 1 ≤ n+1 by omega)).trans_lt (by simpa))
  have hs : Summable (term a) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (by positivity) (ok n).le) ?_
      ((summable_geometric_of_lt_one lo.le hi).mul_left (a/(1-a)))
    intro n
    have h : a^(n+1) ≤ a := by simpa using pow_le_pow_of_le_one lo.le hi.le (show 1 ≤ n+1 by omega)
    refine (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hi)
      (sub_le_sub_left h (1:ℝ))).trans_eq ?_
    rw [pow_succ]
    ring
  let D (n : ℕ) := log (1-a^(n+1))
  have pair (n : ℕ) :
      D (n+1)-D n ≤ (1-a)*term a n ∧
      (1-a)*term a (n+1) ≤ a*(D (n+1)-D n) := by
    have u := log_le_sub_one_of_pos (div_pos (ok (n+1)) (ok n))
    have v := log_le_sub_one_of_pos (div_pos (ok n) (ok (n+1)))
    rw [log_div (ok (n+1)).ne' (ok n).ne'] at u
    rw [log_div (ok n).ne' (ok (n+1)).ne'] at v
    constructor
    · refine u.trans_eq ?_
      unfold term
      have hn := ok n
      field_simp
      rw [pow_succ a (n+1)]
      ring
    · refine le_trans (b := a * (1 - (1-a^(n+1))/(1-a^(n+1+1)))) ?_ ?_
      · unfold term
        have hn := ok (n+1)
        apply le_of_eq
        field_simp
        rw [pow_succ a (n+1)]
        ring
      · apply mul_le_mul_of_nonneg_left _ lo.le
        unfold D
        linarith
  have dt : Tendsto D atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one lo.le hi).mul_const a
    have hn := (ht.const_sub 1).log (by simp)
    simpa only [zero_mul, sub_zero, log_one, pow_succ, D] using hn
  have d0 : D 0 = log (1-a) := by simp [D]
  have dl := dt.sub_const (D 0)
  rw [d0, zero_sub] at dl
  have left := le_of_tendsto_of_tendsto dl
    (hs.hasSum.tendsto_sum_nat.const_mul (1-a)) (Eventually.of_forall fun n => by
      dsimp only
      rw [← d0, ← sum_range_sub D n, mul_sum]
      exact sum_le_sum fun i _ => (pair i).1)
  have right := le_of_tendsto_of_tendsto
    (((summable_nat_add_iff 1).mpr hs).hasSum.tendsto_sum_nat.const_mul (1-a))
    (dl.const_mul a) (Eventually.of_forall fun n => by
      dsimp only
      rw [← d0, ← sum_range_sub D n, mul_sum, mul_sum]
      exact sum_le_sum fun i _ => (pair i).2)
  refine ⟨left, ?_⟩
  unfold rate
  rw [← hs.sum_add_tsum_nat_add 1, sum_range_one, mul_add]
  have h : (1-a)*term a 0 = a := by
    simp only [term, Nat.zero_add, pow_one]
    exact mul_div_cancel₀ _ (sub_pos.mpr hi).ne'
  rw [h]
  linarith

theorem weak :
    Tendsto (fun x : ℝ => x * rate (1-x) / (-log x)) (𝓝[>] 0) (𝓝 1) := by
  have small := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).const_div_atTop 1
  have lim : Tendsto (fun x : ℝ => 1 + 1 / (-log x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using small.const_add 1
  have near : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [near] with x hx
    have b := (bounds (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)).1
    rw [sub_sub_cancel] at b
    exact (one_le_div (neg_pos.mpr (log_neg hx.1 hx.2))).mpr b
  · filter_upwards [near] with x hx
    have b := (bounds (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)).2
    rw [sub_sub_cancel] at b
    have lp := log_neg hx.1 hx.2
    have hp := neg_pos.mpr lp
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith [hx.1]

end WeakRate
#print axioms WeakRate.bounds
#print axioms WeakRate.weak
