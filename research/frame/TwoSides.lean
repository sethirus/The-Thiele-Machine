import FirstDay

/- A one-coordinate estimate with different prices on opposite sides.
   f is the success score summed over a subensemble of mass c. -/
noncomputable section
open Majority Finset FairWidth Real
namespace TwoSides
def bad (n : ℕ) : Finset (Word n) := univ.filter fun m => n < 2*m.card
def good (n : ℕ) : Finset (Word n) := univ.filter fun m => ¬n < 2*m.card
def odds (p : ℝ) := p/(1-p)
variable {n : ℕ} {p : ℝ}

theorem split (f : Word n → ℝ) :
    (∑ m ∈ bad n, f m) + (∑ m ∈ good n, f m) = ∑ m, f m :=
  sum_filter_add_sum_filter_not _ _ _

theorem red (p : ℝ) (n : ℕ) : ∑ m ∈ bad n, weight p m = Majority.failure p n := by
  rw [Majority.failure,Mask.all]; rfl

theorem green (p : ℝ) (n : ℕ) : ∑ m ∈ good n, weight p m = 1-Majority.failure p n := by
  have h := split (fun m : Word n => weight p m)
  rw [red,Mask.total] at h
  linarith

theorem pos (hp : 0 < p) (lt : p < 1/2) (m : Word n) : 0 ≤ weight p m := by
  have : 0 < 1-p := by linarith
  unfold weight; positivity

theorem line (odd : Odd n) (hp : 0 < p) (lt : p < 1/2)
    {c : ℝ} (f : Word n → ℝ) (caps : ∀ i, 0 ≤ f i ∧ f i ≤ c)
    (wash : ∑ i, weight (1/2) i * f i ≤ c/2) :
    ∑ i ∈ bad n, weight p i * f i ≤
      odds p * ∑ i ∈ good n, weight p i * (c-f i) := by
  have d : 0 < drift p := by
    unfold drift
    linarith [log_lt_log hp (show p < 1-p by linarith)]
  have a : 0 < 1-p := by linarith
  have ratio : odds p = exp (-(2 * drift p)) := by
    rw [odds,drift,show -(2*((log (1-p)-log p)/2)) = log p-log (1-p) by ring,
      exp_sub,exp_log hp,exp_log a]
  let b := exp (-(n:ℝ)*price p - drift p)
  have g : ∑ i ∈ good n, weight (1/2) i = 1/2 := by
    rw [green,CardExact.half odd]; norm_num
  rw [← split] at wash
  calc
    _ ≤ b * ∑ i ∈ bad n, weight (1/2) i * f i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h : 1 ≤ excess i := by
        have j := (mem_filter.mp hi).2
        unfold excess
        have : n+1 ≤ 2*i.card := j
        have r : (n:ℝ)+1 ≤ 2*(i.card:ℝ) := by exact_mod_cast this
        linarith
      rw [← mul_assoc b, mul_comm b,likelihood hp lt]
      apply mul_le_mul_of_nonneg_right _ (caps i).1
      apply mul_le_mul_of_nonneg_left _ (by rw [fair]; positivity)
      exact exp_le_exp.mpr (by nlinarith)
    _ ≤ b * ∑ i ∈ good n, weight (1/2) i * (c-f i) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simp only [mul_sub,sum_sub_distrib,← sum_mul,g]
      linarith
    _ ≤ _ := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      have h : excess i ≤ -1 := by
        have j := (mem_filter.mp hi).2
        obtain ⟨k,e⟩ := odd
        have u : 2*i.card+1 ≤ n := by omega
        have r : 2*(i.card:ℝ)+1 ≤ n := by exact_mod_cast u
        unfold excess
        linarith
      rw [← mul_assoc,← mul_assoc (odds p),likelihood hp lt,ratio,
        mul_comm b,mul_left_comm (exp _),← exp_add]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (caps i).2)
      apply mul_le_mul_of_nonneg_left _ (by rw [fair]; positivity)
      exact exp_le_exp.mpr (by nlinarith)

#print axioms split
#print axioms red
#print axioms green
#print axioms pos
#print axioms line
end TwoSides
