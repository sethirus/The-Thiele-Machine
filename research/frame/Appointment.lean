import ThieleBook.SealedMemory

/- One reset on the first wire. A choice between two times can itself
   convey a bit when a reader outside the box makes the appointment. -/
noncomputable section
open scoped ComplexOrder
open QuantumMemory Finset
namespace Appointment

abbrev Word := Bool × Bool
abbrev Three := Word × Bool
def zero : Word := (false,false)
def change (early : Bool) (x : Word) : Word :=
  if early then (x.2,false) else (false,x.1)

theorem outside : ∀ x : Word, x ≠ (true,true) → change x.1 x = zero := by decide

theorem fixed : ∀ early : Bool, ∃ x : Word,
    x ≠ (true,true) ∧ change early x ≠ zero := by decide

variable {A : Type} [Fintype A] [DecidableEq A]

theorem full : ∑ i : A, (basisState i).m = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  have cell (i : A) : (basisState i).m x y = if x=y ∧ i=x then 1 else 0 := by
    change Matrix.diagonal (fun z => ((ProbDistribution.constant i z : ℝ) : ℂ)) x y = _
    by_cases h : x=y
    · subst y
      by_cases k : i=x <;> simp [ProbDistribution.constant_eq, k]
    · simp [h]
  simp_rw [cell]
  by_cases e : x=y <;> simp [Matrix.one_apply,e]

def hit (C : CPTPMap Three Three) (x : Three) : ℝ :=
  ∑ b : Bool, ((C (basisState x)).m (zero,b) (zero,b)).re

theorem total (C : CPTPMap Three Three) (u : C.map 1 = 1) :
    ∑ x, hit C x = 2 := by
  have h : ∑ x : Three, (C (basisState x)).m = 1 := by
    change ∑ x : Three, C.map (basisState x).m = 1
    rw [← map_sum,full,u]
  unfold hit
  rw [sum_comm]
  simp_rw [← Complex.re_sum,← Matrix.sum_apply,h]
  simp

theorem limit (C : CPTPMap Three Three) (u : C.map 1 = 1) :
    hit C (zero,false) + hit C ((true,false),false) + hit C ((false,true),false) ≤ 2 := by
  let s : Finset Three := {(zero,false),((true,false),false),((false,true),false)}
  have l : ∑ x ∈ s, hit C x ≤ ∑ x, hit C x := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    apply sum_nonneg
    intro b _
    exact (Complex.le_def.mp ((C (basisState i)).psd.diag_nonneg (i := (zero,b)))).1
  rw [total C u] at l
  simpa [s,zero,add_assoc] using l

#print axioms outside
#print axioms fixed
#print axioms total
#print axioms limit
end Appointment
