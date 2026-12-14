import MaskDecision
import MaskIntegers
import MaskPadding
import WidthLimit

/- Both protocols and the reader exclusion. Work with the definitions
   of feasibility directly, including all the random choices of the reader. -/
noncomputable section
open MaskCount MaskCap MaskDecision MaskIntegers WidthLaw WidthLimit
namespace MaskCards
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

theorem refuse {n : ℕ} (le : n ≤ 88) : ¬ bell quarter (1/4) 1000000 n := by
  apply ruleOut (s := MaskIntegers.slope 88 44) (by unfold MaskIntegers.slope; positivity)
  have bound : 1/4 < (1000000:ℝ)*(common quarter (MaskIntegers.slope 88 44) 88 - MaskIntegers.slope 88 44/2) := by
    rw [ratio,rows44]
    norm_num [MaskIntegers.slope]
  push_cast
  linarith only [bound,MaskPadding.fewer (MaskIntegers.slope 88 44) le]

theorem reader : bell quarter (1/4) 1000000 89 := by
  apply acceptCards (n := 89) ⟨44,rfl⟩
  rw [chance,loss89]
  norm_num

theorem minimum : least (bell quarter (1/4)) 1000000 = 89 := by
  obtain ⟨_,ok,ub⟩ := attained (by decide : 0 < 89) reader
  by_contra ne
  exact refuse (by omega) ok

theorem memory :
    RefillRun.can quarter 87 (999999*86) 1000000 (3/4) ∧
    pair quarter (1/4) 1000000 87 := by
  apply store (n := 87) (D := 500000) (t := 999999) ⟨43,rfl⟩ rfl
  all_goals rw [chance,loss87]; norm_num

theorem strict : pair quarter (1/4) 1000000 87 ∧ ¬ bell quarter (1/4) 1000000 87 :=
  ⟨memory.2, refuse (by decide)⟩

#print axioms refuse
#print axioms reader
#print axioms minimum
#print axioms memory
#print axioms strict
end MaskCards
