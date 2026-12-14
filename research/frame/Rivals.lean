import Watch

/- Without the input shortage there is no positive lower bound
   independent of the length. Even the same wash and the same reader
   leave open an exponential change in the chance of yes. -/
noncomputable section
open Majority Watch Finset
namespace Rivals
variable {n : ℕ}

def zeros (n : ℕ) : ProbDistribution (Word n) :=
  ProbDistribution.mk' (fun s => if s = ∅ then 1 else 0)
    (by intro i; dsimp; split <;> norm_num) (by simp)

theorem from_zeros (n : ℕ) (p : Prob) (s : Word n) :
    (Mask.noisy p (zeros n) s : ℝ) = weight p s := by
  have h (m : Word n) : Mask.swap m s = ∅ ↔ m = s := by
    rw [Mask.commute, ← (Mask.change s).injective.eq_iff (a := m) (b := s)]
    change Mask.swap s m = ∅ ↔ Mask.swap s m = Mask.swap s s
    simp [Mask.swap]
  rw [Mask.entry]
  change (∑ m, weight p m * (if Mask.swap m s = ∅ then 1 else 0)) = _
  simp [h]

def common (n : ℕ) := Mask.noisy Mask.fair (zeros n)

theorem stationary (p : Prob) (s : Word n) :
    (Mask.noisy p (common n) s : ℝ) = 1/2^n := by
  simp_rw [Mask.entry,common,Mask.blank,← sum_mul,Mask.total,one_mul]

def reader (odd : Odd n) : Word n → Prob :=
  fun s => if (vote odd s).1 then 1 else 0

theorem fair_read (odd : Odd n) (p : Prob) :
    chance (reader odd) (Mask.noisy p (common n)) = 1/2 := by
  have h := (Equiv.sum_comp (⟨compl,compl,compl_compl,compl_compl⟩ : Equiv.Perm (Word n))
    (fun s => (reader odd s : ℝ)*(Mask.noisy p (common n) s : ℝ)))
  change (∑ s : Word n, (reader odd sᶜ : ℝ)*(Mask.noisy p (common n) sᶜ : ℝ)) =
    chance (reader odd) (Mask.noisy p (common n)) at h
  have t : ∑ s, (Mask.noisy p (common n) s : ℝ) = 1 := (Mask.noisy p (common n)).2
  suffices e : chance (reader odd) (Mask.noisy p (common n)) +
      chance (reader odd) (Mask.noisy p (common n)) = 1 by linarith
  conv_lhs => lhs; rw [← h]
  refine Eq.trans ?_ t
  rw [chance,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [stationary,reader,paired]
  cases (vote odd i).1 <;> simp

theorem rare (odd : Odd n) {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) :
    chance (reader odd) (Mask.noisy p (zeros n)) ≤ base p ^ n := by
  apply le_trans _ (tail hp half n)
  rw [← Vote.probability odd,Mask.all]
  apply le_of_eq
  unfold chance
  refine sum_congr rfl fun m _ => ?_
  rw [from_zeros]
  unfold reader
  cases (vote odd m).1 <;> simp
#print axioms from_zeros
#print axioms fair_read
#print axioms rare
end Rivals
