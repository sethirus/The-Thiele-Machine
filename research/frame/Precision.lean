import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/- Conditional arithmetic in room-temperature kT units. The uncertainty
   is an input, with no statistical interpretation assumed. -/
namespace Precision
open Real

theorem magnetic (x u : ℝ)
    (x₀ : 1.445 ≤ x) (x₁ : x ≤ 1.455)
    (u₀ : 0.345 ≤ u) (u₁ : u ≤ 0.355) :
    2.11 < (x - log 2) / u ∧ (x - log 2) / u < 2.21 := by
  have hu : 0 < u := by linarith
  rw [lt_div_iff₀ hu, div_lt_iff₀ hu]
  constructor
  · linarith only [x₀, u₁, log_two_lt_d9]
  · linarith only [x₁, u₀, log_two_gt_d9]

theorem tilted (x u : ℝ)
    (x₀ : 0.705 ≤ x) (x₁ : x ≤ 0.715) (u₀ : 0.025 ≤ u) :
    0 < x - log 2 ∧ x - log 2 < u := by
  constructor
  · linarith only [x₀, log_two_lt_d9]
  · linarith only [x₁, u₀, log_two_gt_d9]

theorem control :
    (0.05 : ℝ) < 2 * 0.03 ∧
    ∃ x u : ℝ, 0.045 < x ∧ x < 0.055 ∧ 0.025 < u ∧ u < 0.035 ∧ 2*u < x := by
  refine ⟨by norm_num, 0.054, 0.026, ?_⟩
  norm_num

theorem feedback (x u t : ℝ)
    (x₀ : 0.525 ≤ x) (x₁ : x ≤ 0.535) (u₁ : u ≤ 0.0055)
    (t₀ : 0.775 ≤ t) (t₁ : t ≤ 0.785) :
    x + u < log 2 ∧ 0 < t*log 2 - x ∧ t*log 2 - x < 0.020 := by
  have lo := mul_le_mul t₀ log_two_gt_d9.le (by norm_num) (by linarith : 0 ≤ t)
  have hi := mul_le_mul t₁ log_two_lt_d9.le (by linarith [log_two_gt_d9]) (by norm_num)
  exact ⟨by linarith [log_two_gt_d9], by linarith, by linarith⟩

theorem nominal :
    (2:ℝ)*0.005 < 0.78*log 2 - 0.53 ∧ 0.78*log 2 - 0.53 < 2.2*0.005 := by
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

end Precision

#print axioms Precision.magnetic
#print axioms Precision.tilted
#print axioms Precision.control
#print axioms Precision.feedback
#print axioms Precision.nominal
