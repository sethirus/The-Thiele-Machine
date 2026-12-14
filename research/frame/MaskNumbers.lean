import MaskDecision
import MaskIntegers
import MaskPadding

/- Turn the printed table into three actual decoder bounds.
   A bound for width 78 works at every smaller width too. -/
noncomputable section
open Majority MaskCap MaskCount MaskSteps MaskDecision MaskIntegers
namespace MaskNumbers

variable {n D k : ℕ} {h d c r : ℝ}

theorem row (le : n ≤ 78) (days : 3 ≤ D) (lo : 0 < d)
    (high : d ≤ common quarter (MaskIntegers.slope 78 k) 78)
    (bh : MaskIntegers.slope 78 k ≤ h * (2*common quarter (MaskIntegers.slope 78 k) 78))
    (hh : 0 ≤ h) (hc : h ≤ c) (pos : 0 < few D d)
    (target : h+(c-h)/few D d ≤ r) : Nonempty (Line n D c r) := by
  have cmp := MaskPadding.fewer (MaskIntegers.slope 78 k) le
  have p := lo.trans_le (high.trans cmp)
  refine ⟨⟨MaskIntegers.slope 78 k,d,h,days,?_,lo,high.trans cmp,MaskPadding.ceiling _ _,?_,hc,pos,target⟩⟩
  · unfold MaskIntegers.slope; positivity
  · rw [div_le_iff₀ (by positivity)]
    exact bh.trans (mul_le_mul_of_nonneg_left (by linarith) hh)

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

theorem first (le : n ≤ 78) :
    Nonempty (Line n 100000 1 (921/1000)) := by
  apply row (k := 39) (h := 852/1000) (d := 7870/10^9) le
  all_goals try rw [ratio,rows39]
  all_goals norm_num [MaskIntegers.slope,few,Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

theorem second (le : n ≤ 78) :
    Nonempty (Line n 500000 (921/1000) (788/1000)) := by
  apply row (k := 40) (h := 746/1000) (d := 2998/10^9) le
  all_goals try rw [ratio,rows40]
  all_goals norm_num [MaskIntegers.slope,few,Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

theorem third (le : n ≤ 78) :
    Nonempty (Line n 400000 (788/1000) (747/1000)) := by
  apply row (k := 41) (h := 670/1000) (d := 1113/10^9) le
  all_goals try rw [ratio,rows41]
  all_goals norm_num [MaskIntegers.slope,few,Finset.sum_range_succ,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

#print axioms row
#print axioms first
#print axioms second
#print axioms third
end MaskNumbers
