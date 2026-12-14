import SignalDepth

/- Keep the base of the logarithm visible throughout the finite comparison. -/
noncomputable section
open Real SignalDepth ReservoirLimit
namespace SignalExample

theorem bill :
    log (price (1/2) (1/4) (1/16) * ((2:ℝ)^59)) =
      (59 - (2 + 16 + 2*(4/11)*3)) * log 2 := by
  have e : log ((1:ℝ)/4) = -2 * log 2 := by
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    push_cast
    ring
  have f : log ((1:ℝ)/4/2) = -3 * log 2 := by
    rw [log_div (by norm_num) (by norm_num),e]
    ring
  unfold price SignalStep.charge
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity),log_mul (by positivity) (by positivity),log_rpow (by norm_num),
    log_rpow (by norm_num), e,f]
  norm_num [other]
  ring

theorem depth64 {W : ℕ} (h : depth (1/2) (1/4) 64 W) : W ≤ 2^59 := by
  by_contra! large
  have g := trial (by norm_num) (by norm_num) (by norm_num)
    (show (0:ℝ) < 1/16 by norm_num) (by norm_num) h (by positivity) large
  have e : log ((1:ℝ)/4) = -2 * log 2 := by
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    push_cast
    ring
  have c := ReservoirLimit.finite
  rw [Nat.cast_pow,Nat.cast_ofNat,bill,c.2.1,allowance,c.1,e] at g
  norm_num at g
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

theorem comparison :
    112 < (1 + 4*(1/2 : ℝ))/(1-1/2) + 64 * old (1/2) := by
  norm_num [old]

theorem earlier :
    (2 : ℝ)^(112 : ℕ) <
      2 ^ ((1 + 4*(1/2 : ℝ))/(1-1/2) + 64 * old (1/2)) * log 4 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  have g : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith
  have t := rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) comparison
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) g)
  exact_mod_cast t

end SignalExample
#print axioms SignalExample.bill
#print axioms SignalExample.depth64
#print axioms SignalExample.comparison
#print axioms SignalExample.earlier
