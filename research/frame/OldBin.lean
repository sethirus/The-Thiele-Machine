import OldRate
import AgeWires
import Mathlib.Data.Fintype.Powerset

/- Recover the one-row binomial mixture from individual digits for
   every odd length. Enumerate subsets of wrong digits, not positions
   in a supplied count table. -/
noncomputable section
open Finset AgeRisk OldRate
namespace OldBin
variable {r m : ℕ} {q : ℝ}

def word (r : ℕ) : Finset (Fin r) ≃ Word r where
  toFun s i := decide (i ∈ s)
  invFun x := univ.filter fun i => x i
  left_inv s := by ext; simp
  right_inv x := by funext; simp

def weight (q : ℝ) (x : Word r) := ∏ i, prob q (x i)

theorem digits (s : Finset (Fin r)) (a b : ℝ) :
    ∏ i, (if i ∈ s then a else b) = a^s.card*b^(r-s.card) := by
  rw [prod_ite]
  have e : univ.filter (fun i => i ∉ s) = univ \ s :=
    by ext i; simp
  simp [e,card_sdiff_of_subset]

theorem mass (s : Finset (Fin r)) (q : ℝ) :
    weight q (word r s) = prob q true ^ s.card * prob q false ^ (r-s.card) := by
  refine Eq.trans ?_ (digits s _ _)
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [word,h]

theorem counts (q : ℝ) (r : ℕ) (f : ℕ → ℝ) :
    ∑ x : Word r, weight q x * f ((word r).symm x).card =
      ∑ i ∈ range (r+1), atom q r i * f i := by
  rw [← Equiv.sum_comp (word r) (fun x => weight q x * f ((word r).symm x).card)]
  simp only [Equiv.symm_apply_apply,mass]
  have e := sum_powerset_apply_card (x := (univ : Finset (Fin r)))
    (fun i => prob q true ^ i * prob q false ^ (r-i) * f i)
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  refine e.trans (sum_congr rfl ?_)
  intro i _
  unfold atom
  ring

theorem total (q : ℝ) (r : ℕ) : ∑ x : Word r, weight q x = 1 := by
  simpa [normalized] using counts q r (fun _ => 1)


theorem error (q : ℝ) (m : ℕ) :
    ∑ x : Word (2*m+1), weight q x *
      (if m < ((word _).symm x).card then (1:ℝ) else 0) = tail q m := by
  rw [counts q _ (fun i => if m < i then 1 else 0),
    show 2*m+1+1 = m+1+(m+1) by omega,sum_range_add]
  have a : (∑ i ∈ range (m+1), atom q (2*m+1) i*(if m < i then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [show ¬m < i by have := mem_range.mp hi; omega]
  rw [a,zero_add,← sum_range_reflect _ (m+1)]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  simp only [if_pos (show m < m+1+(m+1-1-i) by omega),mul_one]
  exact congrArg (atom q (2*m+1)) (by omega)

#print axioms digits
#print axioms mass
#print axioms counts
#print axioms total
#print axioms error
end OldBin
