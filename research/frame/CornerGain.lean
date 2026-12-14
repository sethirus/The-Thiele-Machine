import HessianGain

noncomputable section
open Matrix ShiftedGain
open scoped ComplexOrder MatrixOrder
namespace CornerGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def both (X Y : Mat) : Big := fromBlocks X 0 0 Y
def corner (T : Mat) : Big := fromBlocks (0 : Mat) T 0 (0 : Mat)

omit [DecidableEq n] in
lemma dot (X Y : Mat) (z : n ⊕ n → ℂ) :
    star z ⬝ᵥ (both X Y *ᵥ z) =
    star (z ∘ Sum.inl) ⬝ᵥ (X *ᵥ (z ∘ Sum.inl)) +
    star (z ∘ Sum.inr) ⬝ᵥ (Y *ᵥ (z ∘ Sum.inr)) := by
  simp only [both, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  rw [← Sum.elim_comp_inl_inr (star z), sumElim_dotProduct_sumElim]
  rfl

omit [DecidableEq n] [Fintype n] in
lemma herm {X Y : Mat} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    (both X Y).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [both, fromBlocks, hx.apply, hy.apply]

omit [DecidableEq n] in
theorem pd {X Y : Mat} (hx : X.PosDef) (hy : Y.PosDef) : (both X Y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨herm hx.1 hy.1, ?_⟩
  intro z hz
  rw [dot]
  by_cases e : z ∘ Sum.inl = 0
  · have ne : z ∘ Sum.inr ≠ 0 := by
      intro eq
      apply hz
      rw [← Sum.elim_comp_inl_inr z, e, eq]
      ext i
      cases i <;> rfl
    rw [e, star_zero, zero_dotProduct, zero_add]
    exact hy.dotProduct_mulVec_pos ne
  exact add_pos_of_pos_of_nonneg (hx.dotProduct_mulVec_pos e)
    ((posSemidef_iff_dotProduct_mulVec.mp hy.posSemidef).2 _)

omit [DecidableEq n] in
theorem order {X Y U V : Mat} (hx : X ≤ U) (hy : Y ≤ V) : both X Y ≤ both U V := by
  rw [Matrix.le_iff, sub_eq_add_neg, both, both, fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]
  have h := Matrix.le_iff.mp hx
  have k := Matrix.le_iff.mp hy
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨herm h.1 k.1, fun z => ?_⟩
  rw [← both, dot]
  exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp h).2 _)
    ((posSemidef_iff_dotProduct_mulVec.mp k).2 _)

omit [DecidableEq n] in
lemma pairing (T : Mat) (Z : Big) : pair (corner T) Z = pair T Z.toBlocks₁₂ := by
  simp [AxesGain.split, Fintype.sum_prod_type, Fintype.sum_sum_type, corner, fromBlocks,
    toBlocks₁₂]

omit [DecidableEq n] in
lemma equation {T X Y : Mat} {Z : Big} {s r : ℝ} (h : op s r (both X Y) Z = corner T) :
    (1-s) • (X * Z.toBlocks₁₂) + s • (Z.toBlocks₁₂ * Y) + r • Z.toBlocks₁₂ = T := by
  rw [← fromBlocks_toBlocks Z] at h
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk, both, corner, fromBlocks_multiply,
    fromBlocks_smul, fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h
  exact congrArg Matrix.toBlocks₁₂ h

#print axioms pd
#print axioms order
#print axioms pairing
#print axioms equation
end CornerGain
