import MaskCount

/- Evaluate the two finite sums without a real-number oracle. The
   denominator is 4^n. The likelihood threshold is 3^(n-k)/2^n. -/
open Finset MaskCap MaskCount
namespace MaskIntegers

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

def bin (n i : ℕ) := n.factorial / (i.factorial * (n-i).factorial)
def overlap (n k : ℕ) :=
  total (fun i => bin n i * min (3^(n-i)) (3^(n-k))) (n+1)
def bad (n : ℕ) :=
  total (fun i => bin n i * (if n < 2*i then 3^(n-i) else 0)) (n+1)

noncomputable section
def slope (n k : ℕ) : ℝ := 3^(n-k) / 2^n

theorem sum (f : ℕ → ℕ) (i : ℕ) :
    (total f i : ℝ) = ∑ j ∈ range i, (f j : ℝ) := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total,Nat.cast_add,ih,sum_range_succ]

theorem ratio (n k : ℕ) :
    common quarter (slope n k) n = (overlap n k : ℝ)/4^n := by
  rw [table,overlap,sum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [bin,← Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp hi)),
      Nat.cast_mul,Nat.cast_min,Nat.cast_pow,Nat.cast_pow,mul_div_assoc,slope,
      div_div]
  have e : (2:ℝ)^n*2^n = 4^n := by rw [← mul_pow]; norm_num
  rw [e]
  norm_num [min_div_div_right (show (0:ℝ) ≤ 4^n by positivity)]

theorem chance (n : ℕ) : Majority.failure quarter n = (bad n : ℝ)/4^n := by
  rw [tail,bad,sum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [bin,← Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp hi)),
    Nat.cast_mul,mul_div_assoc]
  split <;> norm_num

end

-- Numerators only. All six equalities reduce in the kernel.
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

theorem rows44 : overlap 88 44 =
    177446221080572151849991370692262846959522251328 := by decide +kernel

theorem rows39 : overlap 78 39 =
    718955290764129251014776665104546196416864 := by decide +kernel

theorem rows40 : overlap 78 40 =
    273919259486727469568944795168877834968048 := by decide +kernel

theorem rows41 : overlap 78 41 =
    101675917391700771391318764943186640169316 := by decide +kernel

theorem loss87 : bad 87 =
    6265076228384317163392818687075807218761425040 := by decide +kernel

theorem loss89 : bad 89 =
    74392455328455908994780695759863020703769854840 := by decide +kernel

#print axioms sum
#print axioms ratio
#print axioms chance
#print axioms rows44
#print axioms rows39
#print axioms rows40
#print axioms rows41
#print axioms loss87
#print axioms loss89
end MaskIntegers
