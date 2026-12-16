import CollectiveLayer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/- Ranks start at zero, with arbitrary tie breaking. The next
   *strictly stronger* layer always precedes a non-unanimous result. -/
noncomputable section
open Finset Real CollectiveLayer
namespace CollectiveRank

def before (n h : ℕ) := ∑ i ∈ range h, n.choose i
def located (n h u : ℕ) := before n h ≤ u ∧ u < before n (h+1)
variable {n h i u v k : ℕ} {y z : ℝ}

theorem tail (hn : 0 < n) (hh : h ≤ n) (hy : 0 ≤ y)
    (margin : √n*y = n-2*h) :
    (before n (h+1) : ℝ) * exp (y^2/2) ≤ (2:ℝ)^n := by
  let t := y / √n
  have sp : 0 < √(n:ℝ) := by positivity
  have tp : 0 ≤ t := by unfold t; positivity
  let f (j : ℕ) := exp (-t)^j * exp t^(n-j) * n.choose j
  have point (j : ℕ) (le : j ≤ h) : n.choose j * exp (y^2) ≤ f j := by
    have e : y^2 = (n-2*h:ℝ)*t := by
      rw [← margin]
      unfold t
      field_simp
    have w : y^2 ≤ j*(-t) + (n-j:ℝ)*t := by
      rw [e]
      have jh : (j:ℝ) ≤ h := by exact_mod_cast le
      linarith [mul_le_mul_of_nonneg_right jh tp]
    unfold f
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add,Nat.cast_sub (le.trans hh),mul_comm _ (n.choose j:ℝ)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr w) (by positivity)
  have high : (before n (h+1):ℝ) * exp (y^2) ≤ (2:ℝ)^n * exp (y^2/2) := by
    calc
      _ = ∑ j ∈ range (h+1), n.choose j * exp (y^2) := by rw [before,Nat.cast_sum,sum_mul]
      _ ≤ ∑ j ∈ range (h+1), f j := sum_le_sum fun j hj => point j (Nat.le_of_lt_succ (mem_range.mp hj))
      _ ≤ ∑ j ∈ range (n+1), f j := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hh))
        intros
        unfold f
        positivity
      _ = (exp (-t)+exp t)^n := (add_pow _ _ _).symm
      _ = (2*cosh t)^n := by rw [cosh_eq]; congr 1; ring
      _ ≤ (2*exp (t^2/2))^n := by gcongr; exact cosh_le_exp_half_sq t
      _ = _ := by
        rw [mul_pow,← exp_nat_mul]
        have e : (n:ℝ)*(t^2/2) = y^2/2 := by
          unfold t
          rw [div_pow,sq_sqrt (by positivity)]
          field_simp
        rw [e]
  apply le_of_mul_le_mul_right _ (exp_pos (y^2/2))
  rw [mul_assoc,← exp_add,show y^2/2+y^2/2 = y^2 by ring]
  exact high

theorem compare (hn : 0 < n) (hh : h ≤ n) (hi : i ≤ n) (hy : 0 ≤ y)
    (margin : √n*y = n-2*h) (old : located n h u)
    (quotient : v = u / 2^k) (new : located n (i+1) v)
    {r : ℝ} (lo : 0 ≤ r) (lt : r < 1) (center : n*r = n-2*i) :
    k * log 2 + y^2/2 ≤ log (n+1:ℝ) + n*(r^2/2+r^4) := by
  have e : n.choose i * 2^k ≤ before n (h+1) := by
    have a : n.choose i ≤ v := by
      have b := new.1
      rw [before,sum_range_succ] at b
      omega
    apply le_trans (Nat.mul_le_mul_right _ a)
    rw [quotient]
    exact (Nat.div_mul_le_self _ _).trans old.2.le
  have le : (n.choose i:ℝ) * (2:ℝ)^k ≤ before n (h+1) := by exact_mod_cast e
  have p : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h' := (mul_le_mul_of_nonneg_right le (exp_pos (y^2/2)).le).trans
    ((tail hn hh hy margin).trans (entropy hi lo lt center))
  rw [mul_assoc, mul_comm (n+1:ℝ), mul_assoc] at h'
  have logle := log_le_log (by positivity) (le_of_mul_le_mul_left h' p)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_exp] at logle

end CollectiveRank
#print axioms CollectiveRank.tail
#print axioms CollectiveRank.compare
