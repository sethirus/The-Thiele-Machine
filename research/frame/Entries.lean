import ThieleBook.SealedMemory

noncomputable section
open scoped MatrixMap
open QuantumMemory SealedMemory Finset
namespace Entries
abbrev W (n : ℕ) := Fin n → Bool
variable {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
def diff (x y : W n) (l : List (Fin n)) :=
  (l.filter fun i => x i != y i).length

theorem positive (x y : W n) (h : x ≠ y) :
    0 < diff x y (List.finRange n) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply List.length_pos_of_mem (a := i)
  simp [hi]

variable (p : Prob) (ρ : MState (R × W n))

theorem entry (i j : R × W n) (l : List (Fin n)) :
    (TickBudget.noisy (noise p) l ρ).m i j =
      ((↑(1-2*(p:ℝ)) : ℂ)^diff i.2 j.2 l) * ρ.m i j := by
  induction l with
  | nil => simp [TickBudget.noisy, diff]
  | cons k l ih =>
    rw [TickBudget.noisy, noise, phase_entries, ih]
    by_cases e : i.2 k = j.2 k
    · simp [diff,e]
    · simp [diff,e,pow_succ',mul_assoc]

def ticked := ((CPTPMap.id (dIn := R)).prod (boxNoise p (List.finRange n))) ρ

theorem square (i j : R × W n) :
    ‖(ticked p ρ).m i j‖^2 =
    ((1-2*(p:ℝ))^2)^diff i.2 j.2 (List.finRange n) * ‖ρ.m i j‖^2 := by
  rw [ticked, joint_noise, entry, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, sq_abs]

theorem fair (i j : R × W n) (h : i.2 ≠ j.2) (e : (p:ℝ) = 1/2) :
    (ticked p ρ).m i j = 0 := by
  rw [ticked, joint_noise, entry,e,show (1:ℝ)-2*(1/2) = 0 by norm_num,
      Complex.ofReal_zero,zero_pow (positive _ _ h).ne',zero_mul]

def weight :=
  ∑ i : R × W n, ∑ j : R × W n, if i.2 = j.2 then 0 else ‖ρ.m i j‖^2

theorem lost :
    4*(p:ℝ)*(1-(p:ℝ))*weight ρ ≤ weight ρ - weight (ticked p ρ) := by
  have le : (1-2*(p:ℝ))^2 ≤ 1 := by nlinarith [p.2.1,p.2.2]
  have bound : weight (ticked p ρ) ≤ (1-2*(p:ℝ))^2 * weight ρ := by
    unfold weight
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    split
    · simp
    next h =>
      rw [square]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa using pow_le_pow_of_le_one (sq_nonneg _) le (positive _ _ h)
  linarith

#print axioms positive
#print axioms entry
#print axioms square
#print axioms fair
#print axioms lost
end Entries
