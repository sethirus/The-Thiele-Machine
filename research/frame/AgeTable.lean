import Ages
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/- Conditional on the last writing and the count moving to second
   place, enumerate all pairs of counts at the next vote. Use
   nonnegative integer scores (one plus the signed score, times D).
   Expectations are exact, including transitions after wrong votes. -/
noncomputable section
open Finset Ages
namespace AgeTable

def good (h b : ℕ) := h < 16 ∧ b < 2
abbrev Pay := ℕ → ℕ → ℝ
def Law (E : Pay → ℝ) :=
  (∀ f g : Pay, (∀ h b, good h b → f h b ≤ g h b) → E f ≤ E g) ∧
  ∀ (a c : ℝ) (f : Pay), E (fun h b => a*f h b+c) = a*E f+c

def young (b i : ℕ) := choose 15 i * 19^(if b = 1 then i else 15-i)
def joint (i j : ℕ) := if mass i j < mass (15-i) (15-j) then 1 else 0
def first (i : ℕ) := if i < 8 then 0 else 1
def raw (h b : ℕ) (f : ℕ → ℕ → ℕ) :=
  total (fun j => nextCount h j * total (fun i => young b i * f i (joint i j)) 16) 16
def init (b : ℕ) (f : ℕ → ℕ → ℕ) :=
  total (fun i => young b i * f i (first i)) 16

def step (f : Pay) (h b : ℕ) :=
  (∑ j ∈ range 16, (nextCount h j : ℝ) *
    ∑ i ∈ range 16, (young b i : ℝ) * f i (joint i j)) / 20^30
def start (b : ℕ) (f : Pay) :=
  (∑ i ∈ range 16, (young b i : ℝ) * f i (first i)) / 20^15

def run (b : ℕ) : ℕ → Pay → ℝ
  | 0 => start b
  | n+1 => fun f => run b n (step f)

theorem count (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.cast_add,ih,sum_range_succ]

def lift (f : ℕ → ℕ → ℕ) : Pay := fun i b => f i b
theorem start_sum (b : ℕ) (f : ℕ → ℕ → ℕ) :
    start b (lift f) = (init b f : ℝ)/20^15 := by
  simp only [start,lift,init,count,Nat.cast_mul]

theorem step_sum (h b : ℕ) (f : ℕ → ℕ → ℕ) :
    step (lift f) h b = (raw h b f : ℝ)/20^30 := by
  simp only [step,lift,raw,count,Nat.cast_mul]

def unitPay (_ _ : ℕ) := 1
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem sums :
    init 0 unitPay = 20^15 ∧ init 1 unitPay = 20^15 ∧
    (List.range 16).all (fun h => decide (raw h 0 unitPay = 20^30 ∧
      raw h 1 unitPay = 20^30)) = true := by decide +kernel

theorem first_gap : 2 * 999997 * D * 20^15 + 1000000 * init 0 score <
    1000000 * init 1 score := by decide +kernel

theorem start_law {b : ℕ} (hb : b < 2) : Law (start b) := by
  have ones : ∑ i ∈ range 16, (young b i : ℝ) = 20^15 := by
    have h : init b unitPay = 20^15 := by
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
      · exact sums.1
      · exact sums.2.1
    have e := congrArg Nat.cast (α := ℕ) (β := ℝ) h
    simpa only [init,count,unitPay,mul_one,Nat.cast_pow,Nat.cast_ofNat] using e
  constructor
  · intro f g le
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le i _ ⟨mem_range.mp hi,by unfold first; split <;> decide⟩
  · intro a c f
    unfold start
    simp_rw [mul_add, mul_left_comm (young _ _ : ℝ) a, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [ones]
    ring

theorem step_law (E : Pay → ℝ) (he : Law E) : Law (fun f => E (step f)) := by
  constructor
  · intro f g le
    apply he.1
    intro h b _
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    intro i hi
    exact mul_le_mul_of_nonneg_left (le i _ ⟨mem_range.mp hi, by unfold joint; split <;> decide⟩)
      (by positivity)
  · intro a c f
    have eq : ∀ h b, good h b →
        step (fun x y => a * f x y + c) h b = a*step f h b + c := by
      intro h b ok
      have e := List.all_eq_true.mp sums.2.2 h (List.mem_range.mpr ok.1)
      have n : raw h b unitPay = 20^30 := by
        have v := of_decide_eq_true e
        obtain ⟨_,bb⟩ := ok
        rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
        · exact v.1
        · exact v.2
      have ones := congrArg Nat.cast (α := ℕ) (β := ℝ) n
      simp only [raw,count,unitPay,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ones
      unfold step
      simp_rw [mul_add, mul_left_comm (young _ _ : ℝ) a, sum_add_distrib, ← mul_sum, ← sum_mul]
      simp_rw [mul_add, mul_left_comm (nextCount _ _ : ℝ) a, ← mul_assoc (nextCount _ _ : ℝ) _ c,
        sum_add_distrib]
      rw [← mul_sum, ← sum_mul, ones]
      ring
    rw [← he.2 a c (step f)]
    exact le_antisymm (he.1 _ _ fun h b ok => (eq h b ok).le)
      (he.1 _ _ fun h b ok => (eq h b ok).ge)

theorem law {b : ℕ} (hb : b < 2) (n : ℕ) : Law (run b n) := by
  induction n with
  | zero => exact start_law hb
  | succ n ih => exact step_law _ ih

#print axioms sums
#print axioms first_gap
#print axioms law
end AgeTable
