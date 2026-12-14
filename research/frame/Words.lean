import Shortage
import Watch

noncomputable section
open Majority Real Watch
namespace Words
variable {n : ℕ}

/-- A continuation can toss its own coins, make further observations and
    return a single decision. Its kernel must depend on the word alone. -/
theorem event {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (q : ProbDistribution (Word n)) (f : Word n → Prob)
    (yes : 1/2 ≤ ∑ s, (f s : ℝ)*(1/2^n)) :
    exp (-2*(Uniform.K p * Shortage.lack q))/4 ≤
      ∑ s, (f s : ℝ)*(Mask.noisy p q s : ℝ) := by
  have ok : 1/2 ≤ ((test f).measure (MState.ofClassical (Mask.noisy Mask.fair q)) true : ℝ) := by
    simpa only [Watch.read,chance,Mask.blank] using yes
  have h := Events.half (test f) _ _ (Shortage.compare hp half q) ok
  rwa [Watch.read] at h
#print axioms event
end Words
