import MaskCards
import MaskNumbers

/- The two minima use the same width convention. No numerical
   hypothesis, decoder restriction or reader restriction is left. -/
noncomputable section
open WidthLaw WidthLimit MaskCount
namespace Million

theorem reject {n : ℕ} (le : n ≤ 78) : ¬ pair quarter (1/4) 1000000 n := by
  obtain ⟨a⟩ := MaskNumbers.first le
  obtain ⟨b⟩ := MaskNumbers.second le
  obtain ⟨c⟩ := MaskNumbers.third le
  have no := MaskDecision.three a b c (by norm_num)
  rw [show (100000:ℕ)+500000+400000 = 1000000 by decide] at no
  exact no

theorem interval :
    79 ≤ least (pair quarter (1/4)) 1000000 ∧
    least (pair quarter (1/4)) 1000000 ≤ 87 := by
  obtain ⟨_,ok,ub⟩ := attained (by decide : 0 < 87) MaskCards.memory.2
  refine ⟨?_,ub⟩
  by_contra! small
  exact reject (by omega) ok

theorem bounds :
    least (bell quarter (1/4)) 1000000 = 89 ∧
    79 ≤ least (pair quarter (1/4)) 1000000 ∧
    least (pair quarter (1/4)) 1000000 ≤ 87 :=
  ⟨MaskCards.minimum,interval⟩

theorem twoHalves :
    let q := Majority.failure quarter 87
    261 < 10^9*q ∧ 10^9*q < 262 ∧
    869/1000 < 1-500000*q ∧ (3:ℝ)/4 < (869/1000)^2 := by
  dsimp only
  rw [MaskIntegers.chance,MaskIntegers.loss87]
  norm_num

#print axioms reject
#print axioms interval
#print axioms bounds
#print axioms twoHalves
end Million
