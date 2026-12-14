import WidthBell

/- Compare the actual and fair experiments, keeping the upper bound
   on each conditional success probability as a variable. -/
noncomputable section
open Finset Majority Watch Alarm WidthBell
namespace MaskCap
variable {n : ℕ} {s c : ℝ} {p : Prob}

def common (p : Prob) (s : ℝ) (n : ℕ) :=
  ∑ m : Word n, min (weight p m) (s * weight (1/2) m)

theorem compare (hs : 0 ≤ s) (f : Word n → ℝ)
    (cap : ∀ m, 0 ≤ f m ∧ f m ≤ c)
    (fair : ∑ m, weight (1/2) m * f m ≤ 1/2) :
    ∑ m, weight p m * f m ≤ s/2 + (1-common p s n)*c := by
  calc
    _ ≤ ∑ m, (s * (weight (1/2) m * f m) +
        (weight p m - min (weight p m) (s * weight (1/2) m)) * c) := by
      apply sum_le_sum
      intro m _
      have u := mul_le_mul_of_nonneg_right
        (min_le_right (weight p m) (s * weight (1/2) m)) (cap m).1
      have v := mul_le_mul_of_nonneg_left (cap m).2
        (sub_nonneg.mpr (min_le_left (weight p m) (s * weight (1/2) m)))
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,Mask.total]
      unfold common
      linarith [mul_le_mul_of_nonneg_left fair hs]

theorem card (hs : 0 ≤ s) (a : Card) :
    common p s a.n - s/2 ≤ falseAlarm p a := by
  let r := respond a.start a.ask
  have cap (m : Word a.n) : 0 ≤ 1 - r m ∧ 1 - r m ≤ 1 := by
    have h : (∑ i, (a.start i : ℝ)) = 1 := a.start.2
    have u : r m ≤ 1 := calc
      _ ≤ ∑ i, (a.start (Mask.swap m i) : ℝ) :=
        sum_le_sum fun i _ => mul_le_of_le_one_left (a.start _).2.1 (a.ask i).2.2
      _ = 1 := by rw [Mask.shift m (fun i => (a.start i : ℝ)), h]
    exact ⟨sub_nonneg.mpr u, sub_le_self _ (caps _ _ m).1⟩
  have avail : 1/2 ≤ ∑ m, weight (1/2) m * r m := by
    rw [← Mask.all]
    change 1/2 ≤ ∑ m ∈ (univ : Word a.n).powerset, weight (Mask.fair:ℝ) m * respond a.start a.ask m
    rw [← WidthBell.read]
    simpa only [chance,Mask.blank] using a.detects
  have u := compare (p := p) hs (fun m => 1-r m) cap (by
    simp only [mul_sub,mul_one,sum_sub_distrib,Mask.total]
    linarith)
  simp only [mul_sub,mul_one,sum_sub_distrib,Mask.total] at u
  rw [falseAlarm,WidthBell.read,Mask.all]
  unfold r at u
  linarith

#print axioms compare
#print axioms card
end MaskCap
