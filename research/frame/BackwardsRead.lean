import TwoBudgets

/- Deductions from the tested block inequalities. The matrix proof
   remains in backwards_read.md for formalization. -/
noncomputable section
open Real Finset
namespace BackwardsRead

theorem add (n : ℕ) (L charge : ℕ → ℝ)
    (layer : ∀ i < n, L i - charge i ≤ L (i+1)) :
    L 0 - (∑ i ∈ range n, charge i) ≤ L n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ]
    linarith [layer n (by omega), h (fun i hi => layer i (by omega))]

theorem blocks (n : ℕ) (pos : 0 < n) (d w : ℕ → ℝ)
    {A : ℝ} (ha : 0 < A) (start : d 0 ≤ 1) (finish : 0 ≤ d n)
    (loss : ∀ i < n, A * exp (-w i) ≤ d i - d (i+1)) :
    n * log (A*n) ≤ ∑ i ∈ range n, w i := by
  let u (j : ℕ) := -(∑ i ∈ range j, w i)
  have z := TwoBudgets.logarithmic n pos (fun j => d j/2) u (A/2) 1
    (by positivity) (by dsimp; linarith)
  have h : ∀ i < n, A/2 * exp (-1*(u i-u (i+1))) ≤ d i/2 - d (i+1)/2 := by
    intro i hi
    rw [show -1*(u i-u (i+1)) = -w i by unfold u; rw [sum_range_succ]; ring]
    linarith [loss i hi]
  specialize z h
  rw [show 2*(A/2) = A by ring] at z
  simpa [u] using z

theorem weights {a p : ℝ} (pa : 0 < a) (pp : 0 < p) (cap : p < 1-a)
    (j : ℕ) (pos : 0 < j) :
    1-(1-p)/a^j < 0 ∧
    1/((1-p)/a^j-1) = a^j/(1-p-a^j) ∧
    a^j/(1-p-a^j) ≤ a^j/(1-p-a) := by
  have lo : 0 < a^j := by positivity
  have hi : a^j ≤ a := by
    simpa using pow_le_pow_of_le_one pa.le (show a ≤ 1 by linarith) pos
  have den : 0 < 1-p-a^j := by linarith
  refine ⟨sub_neg.mpr ((lt_div_iff₀ lo).mpr (by linarith)), ?_, ?_⟩
  · rw [div_sub_one lo.ne']
    field_simp
  · exact div_le_div_of_nonneg_left lo.le (by linarith) (by linarith)

theorem finite :
    (8+64*(3/7+3/37+3/157+3/637)+138*(3/637) : ℝ) < 43 := by norm_num

#print axioms add
#print axioms blocks
#print axioms weights
#print axioms finite
end BackwardsRead
