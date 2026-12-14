import Rivals
import Words

/- A uniform input has shortage zero. If a report can also see
   the mask it can answer a different question. -/
noncomputable section
open Majority Real Watch Rivals
namespace Leak
variable {n : ℕ}

theorem zero (n : ℕ) : Shortage.lack (common n) = 0 := by
  simp [Shortage.lack,common,Mask.blank]

theorem fair_mask (odd : Odd n) :
    chance (reader odd) (Mask.noisy Mask.fair (zeros n)) = 1/2 := by
  rw [← fair_read odd Mask.fair]
  simp only [chance,Mask.blank]

theorem fails : ∃ (p : Prob) (f : Word 3 → Prob),
    0 < (p:ℝ) ∧ (p:ℝ) < 1/2 ∧
    chance f (Mask.noisy Mask.fair (zeros 3)) = 1/2 ∧
    chance f (Mask.noisy p (zeros 3)) < exp (-2*(Uniform.K p * Shortage.lack (common 3)))/4 := by
  let p : Prob := ⟨1/10,by constructor <;> norm_num⟩
  have hp : 0 < (p:ℝ) := by norm_num [p]
  have half : (p:ℝ) < 1/2 := by norm_num [p]
  have odd : Odd 3 := ⟨1,rfl⟩
  refine ⟨p,reader odd,hp,half,fair_mask odd,lt_of_le_of_lt (rare odd hp half) ?_⟩
  have e : base p = 3/5 := by
    have a : (p:ℝ)*(1-p) = (3/10:ℝ)^2 := by norm_num [p]
    rw [base,a,sqrt_sq (by norm_num : (0:ℝ) ≤ 3/10)]
    norm_num
  rw [zero,e]
  norm_num
#print axioms zero
#print axioms fair_mask
#print axioms fails
end Leak
