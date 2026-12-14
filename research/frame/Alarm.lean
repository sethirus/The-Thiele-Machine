import Words
import Rivals

/- A different width, prior and randomized decision rule on each check.
   Only the final word is available to that check. -/
noncomputable section
open Real Finset Majority Watch
namespace Alarm

structure Card where
  n : ℕ
  start : ProbDistribution (Word n)
  ask : Word n → Prob
  detects : 1/2 ≤ ∑ s, (ask s : ℝ)*(1/2^n)

def price (a : Card) := Shortage.lack a.start
def falseAlarm (p : Prob) (a : Card) := chance a.ask (Mask.noisy p a.start)
def used (a : ℕ → Card) (t : ℕ) := ∑ j ∈ range t, price (a j)
def errors (p : Prob) (a : ℕ → Card) (t : ℕ) := ∑ j ∈ range t, falseAlarm p (a j)

theorem clock {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (a : ℕ → Card) {t : ℕ} (pos : 0 < t) (ok : errors p a t ≤ 1/2) :
    (t:ℝ) * log (t/2) ≤ (2*Uniform.K p)*used a t := by
  have loss (j : ℕ) (_ : j < t) :
      1/4 * exp (-(2*Uniform.K p)*(-used a j - -used a (j+1))) ≤
        -errors p a j - -errors p a (j+1) := by
    simp only [used,errors,sum_range_succ, neg_add_rev]
    have h := Words.event hp half (a j).start (a j).ask (a j).detects
    convert h using 1
    · rw [one_div,div_eq_inv_mul]
      congr 2
      unfold price
      ring
    · unfold falseAlarm chance
      ring
  have k : -errors p a 0 - -errors p a t ≤ 1/2 := by simpa [errors] using ok
  have z := TwoBudgets.logarithmic t pos (fun j => -errors p a j)
    (fun j => -used a j) (1/4) (2*Uniform.K p) (by norm_num) k loss
  dsimp only at z
  rw [show 2*(1/4:ℝ)*t = t/2 by ring,show used a 0 = 0 by simp [used]] at z
  simpa using z

open Rivals

def block {n : ℕ} (odd : Odd n) : Card where
  n := n
  start := zeros n
  ask := reader odd
  detects := by simpa only [chance,Mask.blank] using (fair_read odd Mask.fair).ge

theorem bill {n : ℕ} (odd : Odd n) : price (block odd) = n * log 2 := by
  change Shortage.lack (zeros n) = _
  have h (i : Word n) : (zeros n i : ℝ) = if i = ∅ then 1 else 0 := rfl
  rw [Shortage.lack,sum_eq_single (∅ : Word n)]
  · simp [h,log_pow]
  · intro i _ a
    simp [h,a]
  · simp

theorem risk {n : ℕ} (odd : Odd n) (p : Prob) :
    falseAlarm p (block odd) = failure p n := by
  change chance (reader odd) (Mask.noisy p (zeros n)) = _
  rw [← Vote.probability odd,Mask.all]
  unfold chance
  refine sum_congr rfl fun m _ => ?_
  rw [from_zeros]
  unfold reader
  cases (vote odd m).1 <;> simp
#print axioms clock
#print axioms bill
#print axioms risk
end Alarm
