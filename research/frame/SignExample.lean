import SignHistory

/- Check the finite calculation directly on the separating histories.
   No integer rounding or decimal logarithm is supplied by the user. -/
noncomputable section
open Real SignHistory SignRun ReadBlock
namespace SignExample

theorem charge46 :
    log (charge (1/4) (1/8) * (2:ℝ)^46) = 36 * log 2 := by
  have e : log ((1:ℝ)/4) = -2 * log 2 := by
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    push_cast
    ring
  rw [charge,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow (by norm_num),e]
  norm_num
  ring

theorem ceiling : ¬ persists (1/2) (1/4) 64 (2^46) := by
  intro sep
  have a : (64:ℕ) * log 2 ≤ 64 := by
    norm_num
    linarith only [log_two_lt_d9]
  have g := run (p := 1/8) (H := 23) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) sep a
    (by norm_num [initialCap])
  rw [Nat.cast_pow,Nat.cast_ofNat,charge46] at g
  norm_num [last,ReadPair.exponent,fee,extraCost] at g
  linarith only [g,log_two_gt_d9]

end SignExample
#print axioms SignExample.charge46
#print axioms SignExample.ceiling
