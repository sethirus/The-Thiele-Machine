import AgeCoins
import AgeGap

/- Keep the actual fifteen young bits until they have seen their second
   round of noise. Use the old row only for the vote. No conditioning on
   success or on uniform arrangements within a count is needed. -/
noncomputable section
open Finset Ages AgeTable AgeCoins
namespace AgeKernel

def row (b : ℕ) := List.replicate 15 (b == 1)
abbrev Readout := List Bool → ℕ → ℝ

def refresh (f : Readout) (x : List Bool) (b : ℕ) :=
  faces x (fun y => faces (row b) (fun z =>
    f z (joint (ones z) (ones y)))) / 20^30

def experiment (b : ℕ) : ℕ → Readout → ℝ
  | 0 => fun f => faces (row b) (fun z => f z (first (ones z))) / 20^15
  | n+1 => fun f => experiment b n (refresh f)

def same (f : Readout) (g : Pay) :=
  ∀ x b, List.length x = 15 → b < 2 → f x b = g (ones x) b

theorem on_length (x : List Bool) (f g : List Bool → ℝ)
    (e : ∀ y, List.length y = x.length → f y = g y) : faces x f = faces x g := by
  induction x generalizing f g with
  | nil => exact e [] rfl
  | cons a x ih =>
    rw [faces,faces]
    apply ih
    intro y hy
    rw [e (a :: y) (by simp [hy]),e ((!a) :: y) (by simp [hy])]

theorem reduce (x : List Bool) (len : x.length = 15) (f : ℕ → ℝ) :
    faces x (fun y => f (ones y)) =
      ∑ i ∈ range 16, (nextCount (ones x) i : ℝ)*f i := by
  rw [compress x (by omega) f,len]
  rfl

theorem young_counts (b : ℕ) (hb : b < 2) (f : ℕ → ℝ) :
    faces (row b) (fun y => f (ones y)) =
      ∑ i ∈ range 16, (young b i : ℝ)*f i := by
  rw [reduce (row b) (by simp [row]) f]
  apply sum_congr rfl
  intro i hi
  have e := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ends i (List.mem_range.mpr (mem_range.mp hi)))
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [show ones (row 0) = 0 by decide, beq_iff_eq.mp e.1]
  · rw [show ones (row 1) = 15 by decide, beq_iff_eq.mp e.2]

theorem step_reduce {f : Readout} {g : Pay} (e : same f g) :
    same (refresh f) (step g) := by
  intro x b hx hb
  let t (j : ℕ) := ∑ i ∈ range 16, (young b i : ℝ) * g i (joint i j)
  unfold refresh step
  congr 1
  refine Eq.trans ?_ (reduce x hx t)
  apply on_length
  intro y _
  refine Eq.trans ?_ (young_counts b hb (fun i => g i (joint i (ones y))))
  apply on_length
  intro z hz
  exact e z _ (by simpa [row] using hz) (by unfold joint; split <;> decide)

theorem run_reduce {b : ℕ} (hb : b < 2) (n : ℕ) {f : Readout} {g : Pay} (e : same f g) :
    experiment b n f = run b n g := by
  induction n generalizing f g with
  | zero =>
    rw [experiment,run,start]
    refine congrArg (fun t : ℝ => t / 20^15) ?_
    refine Eq.trans ?_ (young_counts b hb (fun i => g i (first i)))
    apply on_length
    intro z hz
    exact e z _ (by simpa [row] using hz) (by unfold first; split <;> decide)
  | succ n ih =>
    rw [experiment,run]
    exact ih (step_reduce e)

def read : Readout := fun x b => AgeGap.answer (ones x) b

theorem long_read : 11/1000 <
    experiment 1 32000000000 read - experiment 0 32000000000 read := by
  have e : same read AgeGap.answer := fun _ _ _ _ => rfl
  rw [run_reduce (by decide) _ e, run_reduce (by decide) _ e]
  exact AgeGap.long_read

#print axioms young_counts
#print axioms step_reduce
#print axioms run_reduce
#print axioms long_read
end AgeKernel
