import SignalSize

/- Split a traceless signal into its two signs. The two halves have
   the same trace, but their squared sizes need not agree. -/
noncomputable section
open Matrix WireNoise WireGauge ShiftedGain SignalSize AxesGain CornerAxes BlockEnergy TwoCopies
open scoped MatrixOrder ComplexOrder
namespace SignalSigns
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem fixed {D : Mat → Mat} (d : WireWeights.Family D) : D 1 = 0 := by
  induction d with
  | basic h => simp only [Matrix.mul_one, h.1, h.2, sub_self]
  | add _ _ i j => simp only [i,j,add_zero]
  | quarter _ i => simp only [i,smul_zero]

theorem unital {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : WashProduct.Product L N)
    (q : ℝ) : N q 1 = 1 := by
  induction h with
  | empty => rfl
  | append _ d _ i => simp only [WashProduct.extend, WashSite.wash, i, fixed d.kind,
      smul_zero, add_zero]

theorem same {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : WashProduct.Product L N)
    (q : ℝ) (X : Mat) : avg (N q X) = avg X := by
  rw [avg, avg, ← WashProduct.symmetric h, unital h]

theorem signs {X : Mat} (h : X.IsHermitian) (tr : avg X = 0) :
    ∃ A B : Mat, A.PosSemidef ∧ B.PosSemidef ∧ X = A-B ∧
      avg A = amt X / 2 ∧ avg B = amt X / 2 ∧ sqr A ≤ sqr X ∧ sqr B ≤ sqr X := by
  let U := h.eigenvectorUnitary
  let x := h.eigenvalues
  let a (i : n) := max (x i) 0
  let b (i : n) := max (-x i) 0
  have p := (copied U a (fun i => le_max_right _ _)).1
  have q := (copied U b (fun i => le_max_right _ _)).1
  have d (i : n) : x i = a i - b i := by
    simp only [a,b]
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_left l, max_eq_right (neg_nonpos.mpr l), sub_zero]
    · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l), zero_sub, neg_neg]
  have s (i : n) : |x i| = a i + b i := by
    simp only [a,b]
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_left l, max_eq_right (neg_nonpos.mpr l), add_zero, abs_of_nonneg l]
    · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l), zero_add, abs_of_nonpos l]
  have ea : axes U (copy U a) = diagR a := StarAlgEquiv.apply_symm_apply _ _
  have eb : axes U (copy U b) = diagR b := StarAlgEquiv.apply_symm_apply _ _
  have ex : axes U X = diagR x := axesOf h
  have eq : X = copy U a - copy U b := by
    apply (axes U).injective
    change axes U X = axes U (copy U a - copy U b)
    rw [map_sub, ea, eb, ex, diagR, diagR, diagR, diagonal_sub]
    congr 1
    funext i
    exact_mod_cast d i
  refine ⟨_,_,p,q,eq,?_⟩
  have balance : avg (copy U a) - avg (copy U b) = 0 := by
    rw [eq, avg, rightSub, sub_div] at tr
    exact tr
  rw [average U ea, average U eb] at balance
  rw [average U ea, average U eb, absolute U h ex, SignalSize.energy U ea,
    SignalSize.energy U eb, SignalSize.energy U ex]
  simp only [s, Finset.sum_add_distrib, add_div]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  all_goals
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    simp only [a,b]
    rcases le_total 0 (x i) with l|l
    · simp [max_eq_left l, max_eq_right (neg_nonpos.mpr l), sq_nonneg]
    · simp [max_eq_right l, max_eq_left (neg_nonneg.mpr l), sq_nonneg]

end SignalSigns
#print axioms SignalSigns.fixed
#print axioms SignalSigns.unital
#print axioms SignalSigns.same
#print axioms SignalSigns.signs
