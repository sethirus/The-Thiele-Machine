import Longer

/- A fixed multiplicative gap in duration for every sufficiently
   large odd width, even when the best width ratio tends to one. -/
noncomputable section
open Majority Finset Real
namespace WideGap
variable {A : ℝ} {p : Prob}

theorem positive (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (n : ℕ) (pos : 0 < n) :
    0 < Majority.failure p n := by
  have u : 0 < 1-(p:ℝ) := by linarith
  have w (s : Word n) : 0 < weight p s := by unfold weight; positivity
  unfold Majority.failure
  apply sum_pos (fun s _ => w s)
  refine ⟨univ,?_⟩
  simp only [mem_filter, mem_powerset, subset_refl, card_univ, Fintype.card_fin, true_and]
  omega

theorem duration (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (a : 0 < A) (b : A < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, Odd n →
      ∃ t : ℕ, 0 < t ∧ RefillRun.can p n ((t-1)*(n-1)) t (1-A) ∧
        ∀ r : ℕ, WidthLaw.bell p (1/2-A) r n → (1+A/4)*(r:ℝ) ≤ t := by
  obtain ⟨lo,hi⟩ := base_range hp lt
  obtain ⟨N,h⟩ := exists_pow_lt_of_lt_one (show 0 < A^2/8 by positivity) hi
  refine ⟨N, fun n hn odd => Longer.gap odd hp lt a b (positive hp lt n odd.pos) ?_⟩
  exact (tail hp lt n).trans ((pow_le_pow_of_le_one lo.le hi.le hn).trans h.le)

#print axioms positive
#print axioms duration
end WideGap
