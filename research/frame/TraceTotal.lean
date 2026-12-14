import ClosedGain

/- Read the trace in any singular axes, without making an assumption
   about which bases a diagonalization procedure returns. -/
noncomputable section
open Matrix ShiftedGain AxesGain CrossGain CornerAxes CornerGain SignGain SliceGain ContinuousGain
open scoped MatrixOrder ComplexOrder
namespace TraceTotal
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

lemma diagonal_rule {x y : n → ℝ} {W : Mat}
    (h : diagR x * W = W * diagR y) (f : ℝ → ℝ) :
    diagR (f ∘ x) * W = W * diagR (f ∘ y) := by
  ext i j
  have e := congrArg (fun T : Mat => T i j) h
  simp only [diagR, diagonal_mul, mul_diagonal, mul_comm _ (y j : ℂ)] at e
  simp only [diagR, diagonal_mul, mul_diagonal, Function.comp_apply]
  by_cases z : W i j = 0
  · rw [z, mul_zero, zero_mul]
  rw [Complex.ofReal_injective (mul_right_cancel₀ z e), mul_comm]

lemma rotate {X : Mat} (h : X.IsHermitian) (V : unitary Mat) {y : n → ℝ}
    (e : axes V X = diagR y) (f : ℝ → ℝ) :
    axes V (cfc f X) = diagR (f ∘ y) := by
  let U := h.eigenvectorUnitary
  let W := (star U : Mat) * (V : Mat)
  have k : axes U X = diagR h.eigenvalues := by
    have z := congrArg (axes U) h.spectral_theorem
    unfold U axes at z ⊢
    rw [StarAlgEquiv.symm_apply_apply] at z
    exact z
  have through (T : Mat) : axes U T * W = W * axes V T := by
    simp only [W, axes, Unitary.conjStarAlgAut_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat) (star U : Mat), U.property.2, Matrix.one_mul,
        ← Matrix.mul_assoc (V : Mat) (star V : Mat), V.property.2, Matrix.one_mul]
  have a := through X
  rw [k,e] at a
  have b := through (cfc f X)
  have l : axes U (cfc f X) = diagR (f ∘ h.eigenvalues) := by
    rw [h.cfc_eq, Matrix.IsHermitian.cfc]
    exact StarAlgEquiv.symm_apply_apply _ _
  rw [l, diagonal_rule a f] at b
  have undo (T : Mat) : (star V : Mat) * ((U : Mat) * (W * T)) = T := by
    unfold W
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat) (star U : Mat), U.property.2, Matrix.one_mul,
      ← Matrix.mul_assoc, V.property.1, Matrix.one_mul]
  rw [← undo (axes V (cfc f X)), ← b, undo]

theorem read_total {C : Mat} {U V : unitary Mat} {u : n → ℝ}
    (e : cross U V C = diagR u) : total C = ∑ i, BlockGain.g (u i) := by
  have k : axes V (Cᴴ * C) = (cross U V C)ᴴ * cross U V C := by
    simp only [axes, cross, Unitary.conjStarAlgAut_symm_apply, ← Matrix.star_eq_conjTranspose,
      Matrix.star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat) (star U : Mat), U.property.2, Matrix.one_mul]
  rw [e, adj] at k
  have a : diagR u * diagR u = diagR (fun i => u i ^ 2) := by
    simp [diagR, diagonal_mul_diagonal, pow_two]
  rw [a] at k
  rw [total, ← trace_axes V, rotate (posSemidef_conjTranspose_mul_self C).isHermitian V k term,
      diagR, trace_diagonal, Complex.re_sum]
  rfl

theorem split (A B : Mat) : total (both A B) = total A + total B := by
  obtain ⟨U,V,e⟩ := choose_axes A
  obtain ⟨P,Q,f⟩ := choose_axes B
  have h : cross (FreeCorner.together U P) (FreeCorner.together V Q) (both A B) =
      diagR (Sum.elim (sv A) (sv B)) := by
    have l : cross (FreeCorner.together U P) (FreeCorner.together V Q) (both A B) =
        both (cross U V A) (cross P Q B) := by
      simp [FreeCorner.together, both, cross, Matrix.star_eq_conjTranspose,
        fromBlocks_conjTranspose, fromBlocks_multiply]
    rw [l,e,f,both,diagR,diagR,fromBlocks_diagonal,diagR]
    congr 1
    funext i
    cases i <;> rfl
  rw [read_total h, read_total e, read_total f, Fintype.sum_sum_type]
  rfl

theorem two (a b : ℝ) : total (tile a b 0 0) = BlockGain.g a + BlockGain.g b := by
  have e : cross 1 1 (tile a b 0 0) = diagR (fun i : Bool => if i then b else a) := by
    ext i j
    cases i <;> cases j <;> simp [cross, tile, diagR, diagonal]
  rw [read_total e, Fintype.sum_bool]
  simp [add_comm]
end TraceTotal
#print axioms TraceTotal.rotate
#print axioms TraceTotal.read_total
#print axioms TraceTotal.split
#print axioms TraceTotal.two
