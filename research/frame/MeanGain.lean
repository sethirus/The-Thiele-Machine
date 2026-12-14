import WeightedGain

/- Compress positive definite squares by adding them with weights
   proportional to their corners. This also proves strict positivity
   of the comparison square without taking a limit. -/
noncomputable section
open Matrix Finset SliceGain AxesGain ShiftedGain
open scoped ComplexOrder MatrixOrder
namespace MeanGain
variable {ι : Type} [Fintype ι]
local notation "Small" => Matrix Bool Bool ℂ

lemma diagonal_size (A : Matrix ι ι ℂ) :
    ∑ i, (A i i).re^2 ≤ pair A A := by
  rw [← mass, Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  apply le_trans _ (single_le_sum (f := fun j => weight A (i,j))
    (fun j _ => Complex.normSq_nonneg _) (mem_univ i))
  simp only [weight, Complex.normSq_apply, pow_two]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma mean_le {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (u x : ι → ℝ) (mass : ∑ i, u i ^ 2 = d*c^2) (left : ∑ i, x i ^ 2 ≤ d*a^2) :
    ∑ i, u i * x i ≤ d*c*a := by
  have e := sum_mul_sq_le_sq_mul_sq univ u x
  rw [mass] at e
  apply le_of_sq_le_sq _ (by positivity)
  convert e.trans (mul_le_mul_of_nonneg_left left (by positivity)) using 1
  ring

lemma positive_sum {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (pos : 0 < ∑ i, u i^2)
    (M : ι → Small) (good : ∀ i, (M i).PosDef) :
    (∑ i, (u i : ℂ) • M i).PosDef := by
  let s := univ.filter fun i => u i ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    have all : ∀ i, u i = 0 := by
      intro i
      by_contra he
      exact h ⟨i,mem_filter.mpr ⟨mem_univ i, he⟩⟩
    simp [all] at pos
  rw [← sum_subset (show s ⊆ univ from filter_subset _ _) (by
    intro i hi hn
    have zero : u i = 0 := by simpa [s] using hn
    simp [zero])]
  apply Matrix.posDef_sum hs
  intro i hi
  exact (good i).smul (Complex.zero_lt_real.mpr
    (lt_of_le_of_ne (hu i) (mem_filter.mp hi).2.symm))

theorem comparison {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (x y u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (mass : ∑ i, u i ^ 2 = d*c^2)
    (left : ∑ i, x i ^ 2 ≤ d*a^2) (right : ∑ i, y i ^ 2 ≤ d*b^2)
    (t : ∀ i, (tile (x i) (y i) (u i) (u i)).PosDef) :
    (tile a b 0 0).PosDef ∧ (tile a b c c).PosDef := by
  let M i := tile (x i) (y i) (u i) (u i)
  have good := positive_sum hu (by rw [mass]; positivity) M t
  let w (i : Bool) : ℂ := if i then ↑(d*c*b - ∑ j, u j * y j)
    else ↑(d*c*a - ∑ j, u j * x j)
  have slack : (Matrix.diagonal w).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    cases i
    · exact Complex.zero_le_real.mpr (sub_nonneg.mpr (mean_le ha hc hd u x mass left))
    · exact Complex.zero_le_real.mpr (sub_nonneg.mpr (mean_le hb hc hd u y mass right))
  have k := good.add_posSemidef slack
  have e : (∑ i, (u i : ℂ) • M i) + Matrix.diagonal w = ((d*c : ℝ) : ℂ) • tile a b c c := by
    have total : ∑ i, (u i : ℂ) * u i = d * ((c : ℂ) * c) := by
      simpa [pow_two] using congrArg Complex.ofReal mass
    ext i j
    cases i <;> cases j <;> simp [Matrix.sum_apply, M, tile, w, Matrix.diagonal, total, mul_assoc]
  rw [e] at k
  have v := k.smul (Complex.zero_lt_real.mpr (inv_pos.mpr (show 0 < d*c by positivity)))
  rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (by positivity))] at v
  refine ⟨?_, v⟩
  rw [show tile a b 0 0 = Matrix.diagonal (fun i : Bool => if i then (b : ℂ) else a) by
        ext i j; cases i <;> cases j <;> simp [tile, Matrix.diagonal], posDef_diagonal_iff]
  intro i
  cases i
  · exact v.diag_pos (i := false)
  · exact v.diag_pos (i := true)

end MeanGain
#print axioms MeanGain.diagonal_size
#print axioms MeanGain.positive_sum
#print axioms MeanGain.comparison
