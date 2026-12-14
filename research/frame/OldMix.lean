import OldMajor
import AgeLayout
import OneRow

/- An arbitrary test of the *next* memory is an ordinary lottery over
   noisy repetitions. The controls choose a store or the majority. -/
noncomputable section
open Finset AgeShift AgeLayout OldMajor AgeRisk
namespace OldMix
variable {r m pad : ℕ} {q : ℝ}

def blank (r : ℕ) : Word r ≃ Board r 0 where
  toFun x _ := x
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by funext j; exact congrArg y (show (0 : Fin (0+1)) = j by omega)

def mean (q : ℝ) (f : Board r 0 → ℝ) (b : Bool) :=
  ∑ x, OldBin.weight q x * f (noisy b x)

theorem forced (q : ℝ) (c : Bool × Bool) (f : Board r 0 → ℝ) (x : Board r 0) :
    pull q c f x = mean q f (command q c x) := by
  unfold pull
  rw [← Equiv.sum_comp (blank r)]
  apply sum_congr rfl
  intro y _
  congr 1
  · simp [OldBin.weight, blank]
  · apply congrArg f
    funext j i
    rw [show j = 0 by omega]
    simp [alter,write,gate,push,toggle,noisy,blank,Bool.xor_comm]

theorem keep (q : ℝ) (a : Bool) (x : Board r 0) :
    command q (false,a) x = vote q x := by
  cases a <;> simp [command,vote,AgeRead.first,show costs q x = AgeRisk.price q (x 0) by
    funext b; simp [costs]]

theorem output (lo : 0 < q) (hi : q < 1) (u : Bool → ℝ) (b : Bool) (m : ℕ) :
    mean q (fun x : Board (2*m+1) 0 => u (vote q x)) b =
      OneRow.read (OldRate.tail q m) (u b) (u (!b)) := by
  have e (x : Word (2*m+1)) :
      u (vote q (noisy b x)) = u b + (if vote q (noisy b x) = b then (0:ℝ) else 1) *
        (u (!b)-u b) := by
    generalize vote q (noisy b x) = a
    cases a <;> cases b <;> simp
  unfold mean
  simp only [e, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, OldBin.total,
    OldMajor.misses lo hi]
  unfold OneRow.read
  ring

theorem next (lo : 0 < q) (hi : q < 1) (c : Bool × Bool)
    (f : Board (2*m+1) 0 → ℝ) :
    |mean q (pull q c f) true - mean q (pull q c f) false| ≤
      (1-2*OldRate.tail q m) * |mean q f true - mean q f false| := by
  have h : 0 < 1-2*OldRate.tail q m := sub_pos.mpr (OldRate.half lo hi m)
  obtain ⟨b,a⟩ := c
  cases b
  · rw [show pull q (false,a) f = fun x => mean q f (vote q x) by
      funext x; rw [forced,keep]]
    rw [output lo hi,output lo hi]
    simp only [Bool.not_true,Bool.not_false,OneRow.read]
    rw [← abs_of_pos h, ← abs_mul]
    exact le_of_eq (congrArg _ (by ring))
  · rw [show pull q (true,a) f = fun _ => mean q f a by
      funext x; rw [forced]; simp [command]]
    simp [mean, ← sum_mul, OldBin.total]
    positivity

#print axioms forced
#print axioms keep
#print axioms output
#print axioms next
end OldMix
