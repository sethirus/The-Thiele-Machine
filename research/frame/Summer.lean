import MaskIntegers
import ReaderMemory
import Parity

/- Same width and noise for the two experiments. The first result
   gives the exact duration. The second gives a possible duration. -/
noncomputable section
open MaskCount WidthLaw
namespace Summer
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

theorem chance : Majority.failure quarter 21 = 7061844859/1099511627776 := by
  have value : MaskIntegers.bad 21 = 28247379436 := by decide +kernel
  rw [MaskIntegers.chance,value]
  norm_num

theorem reader (days : ℕ) :
    bell quarter (1/4) days 21 ↔ days ≤ 38 := by
  have odd : DropLast.applies 21 (none : Option (Fin 21)) := ⟨⟨10,rfl⟩,rfl⟩
  rw [ReaderMemory.iff_card (by norm_num [quarter]) (by norm_num [quarter]) odd,chance]
  constructor
  · intro h
    by_contra! high
    have ge : (39:ℝ) ≤ days := by exact_mod_cast (show 39 ≤ days by omega)
    linarith
  · intro h
    have ge : (days:ℝ) ≤ 38 := by exact_mod_cast h
    linarith

theorem memory :
    ∃ f : ℝ, 79/100 < f ∧ RefillRun.can quarter 21 820 42 f := by
  refine ⟨_,?_,Parity.protocol (l := 21) ⟨10,rfl⟩ quarter 41 ?_ ?_⟩
  all_goals rw [chance]; norm_num

#print axioms chance
#print axioms reader
#print axioms memory
end Summer
