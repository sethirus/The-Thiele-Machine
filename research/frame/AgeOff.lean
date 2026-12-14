import AgeChannel

/- In this basis a disagreement at one site cannot become a diagonal
   entry. Sum absolute values before summing over incoming pairs. -/
noncomputable section
open Finset Matrix AgeNoise AgeChannel AgeRisk
namespace AgeOff
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
variable {q : ℝ}
theorem cross (q : ℝ) (a b x y : Bool) (d : a ≠ b) :
    dep q (cell a b) x y = if x=a ∧ y=b then (q:ℂ) else 0 := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp_all [dep,cell,Matrix.trace,Matrix.diag]

theorem weight (lo : 0 < q) (hi : q < 1) (a b : Bool) :
    (∑ x, ∑ y, ‖dep q (cell a b) x y‖) = if a=b then 1 else q := by
  cases a <;> cases b <;>
    simp [AgeNoise.one,cross q false true _ _ (by decide),cross q true false _ _ (by decide),
      Real.norm_eq_abs,abs_of_pos lo,abs_of_pos (prob_pos lo hi _)]
  all_goals simp [prob]; ring

def coeff (q : ℝ) (bits : S ≃ (I → Bool)) (a b x y : S) :=
  ∏ i, dep q (cell (bits a i) (bits b i)) (bits x i) (bits y i)

omit [Fintype S] [DecidableEq I] in
theorem diag_zero (q : ℝ) (bits : S ≃ (I → Bool)) {a b : S} (e : a ≠ b) (x : S) :
    coeff q bits a b x x = 0 := by
  obtain ⟨i,ne⟩ := Function.ne_iff.mp (bits.injective.ne e)
  apply prod_eq_zero (mem_univ i)
  rw [cross _ _ _ _ _ ne]
  exact if_neg fun h => ne (h.1.symm.trans h.2)

theorem bound (lo : 0 < q) (hi : q < 1) (bits : S ≃ (I → Bool)) {a b : S} (e : a ≠ b) :
    ∑ x, ∑ y, ‖coeff q bits a b x y‖ ≤ q := by
  let f (i : I) (x y : Bool) := ‖dep q (cell (bits a i) (bits b i)) x y‖
  have eq (x : I → Bool) : ∑ y, (∏ i, f i (x i) (bits y i)) =
      ∏ i, ∑ y, f i (x i) y := by
    rw [Equiv.sum_comp bits (fun y => ∏ i, f i (x i) (y i))]
    exact (Fintype.prod_sum (κ := fun _ : I => Bool) (fun i => f i (x i))).symm
  simp only [coeff,norm_prod]
  change ∑ x, ∑ y, (∏ i, f i (bits x i) (bits y i)) ≤ q
  simp_rw [eq]
  rw [Equiv.sum_comp bits (fun x => ∏ i, ∑ y, f i (x i) y)]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i x => ∑ y, f i x y)]
  simp only [f,weight lo hi]
  obtain ⟨i,ne⟩ := Function.ne_iff.mp (bits.injective.ne e)
  rw [← mul_prod_erase _ _ (mem_univ i),if_neg ne]
  apply mul_le_of_le_one_right lo.le
  apply prod_le_one
  · intro j _
    split <;> linarith
  · intro j _
    split <;> linarith

#print axioms cross
#print axioms weight
#print axioms diag_zero
#print axioms bound
end AgeOff
