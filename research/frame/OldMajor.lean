import OldBin
import AgeRule

/- On a single noisy copy of an odd row, compare the actual two
   likelihoods. A vote fails exactly on a strict majority of flips. -/
noncomputable section
open Finset AgeRisk AgeShift OldBin AgeWires
namespace OldMajor
variable {r m : ℕ} {q : ℝ}

def noisy (b : Bool) (x : Word r) : Board r 0 := fun _ => toggle b x

theorem right (q : ℝ) (b : Bool) (x : Word r) :
    AgeRule.odds q (noisy b x) b = weight q x := by
  simp [AgeRule.odds, noisy, likelihood, toggle, weight, Bool.xor_comm b]

theorem wrong (q : ℝ) (b : Bool) (s : Finset (Fin r)) :
    AgeRule.odds q (noisy b (word r s)) (!b) =
      prob q false ^ s.card * prob q true ^ (r-s.card) := by
  simp [AgeRule.odds, noisy, likelihood]
  refine Eq.trans ?_ (digits s _ _)
  apply prod_congr rfl
  intro i _
  cases b <;> by_cases hi : i ∈ s <;> simp [toggle,word,hi]

theorem nearer (lo : 0 < q) (hi : q < 1) {i j : ℕ} (lt : i < j) :
    prob q false ^ i * prob q true ^ j < prob q true ^ i * prob q false ^ j := by
  have a := prob_pos lo hi true
  have b := prob_pos lo hi false
  have c : prob q true < prob q false := by simp [prob]; linarith
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_lt lt
  have d := pow_lt_pow_left₀ c a.le (Nat.succ_ne_zero k)
  rw [Nat.succ_eq_add_one] at d
  rw [h, Nat.add_assoc, pow_add, pow_add]
  convert mul_lt_mul_of_pos_left d (show 0 < prob q false^i * prob q true^i by positivity) using 1 <;> ring

theorem decision (lo : 0 < q) (hi : q < 1) (b : Bool) (x : Word (2*m+1)) :
    vote q (noisy b x) = if m < ((word _).symm x).card then !b else b := by
  obtain ⟨s,rfl⟩ := (word _).surjective x
  rw [Equiv.symm_apply_apply]
  have l := AgeRule.likelihood lo hi (noisy b (word _ s))
  have a := wrong q b s
  have c := right q b (word _ s)
  rw [OldBin.mass] at c
  by_cases h : m < s.card
  · have z := nearer lo hi (show 2*m+1-s.card < s.card by omega)
    rw [mul_comm, mul_comm (prob q true ^ (2*m+1-s.card))] at z
    cases b <;> simp only [Bool.not_false,Bool.not_true] at a <;>
      rw [a,c] at l <;> simp [h,l,z]
    exact Bool.eq_false_iff.mpr (fun f => (not_lt_of_ge z.le) (l.mp f))
  · have z := nearer lo hi (show s.card < 2*m+1-s.card by omega)
    cases b <;> simp only [Bool.not_false,Bool.not_true] at a <;>
      rw [a,c] at l <;> simp [h,l,z]
    exact Bool.eq_false_iff.mpr (fun f => (not_lt_of_ge z.le) (l.mp f))

theorem misses (lo : 0 < q) (hi : q < 1) (b : Bool) (m : ℕ) :
    ∑ x : Word (2*m+1), weight q x *
      (if vote q (noisy b x) = b then (0:ℝ) else 1) = OldRate.tail q m := by
  refine Eq.trans ?_ (OldBin.error q m)
  refine sum_congr rfl fun x _ => ?_
  rw [decision lo hi]
  split <;> simp

#print axioms right
#print axioms wrong
#print axioms nearer
#print axioms decision
#print axioms misses
end OldMajor
