import TraceTotal

/- The entropy half of the induction step for a whole positive
   block matrix. All sizes and entropies are computed here. -/
noncomputable section
open Matrix ShiftedGain CornerGain SignGain SliceGain ContinuousGain ClosedGain
open scoped MatrixOrder ComplexOrder
namespace BlockEntropy
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def H (d : ℝ) (X : Mat) := total X / d - term (pair X X / d)
def small (d : ℝ) (A B C : Mat) :=
  tile (size d A) (size d B) (size d C) (size d C)

omit [DecidableEq n] in
lemma mass (A B C : Mat) :
    pair (fromBlocks A C Cᴴ B) (fromBlocks A C Cᴴ B) =
      pair A A + pair B B + 2 * pair C C := by
  have tr (X Y Z W : Mat) : (fromBlocks X Y Z W).trace = X.trace + W.trace := by
    simp [trace, diag_apply, Fintype.sum_sum_type, fromBlocks]
  simp only [pair, fromBlocks_conjTranspose, conjTranspose_conjTranspose, fromBlocks_multiply,
    tr, trace_add, trace_mul_comm C Cᴴ, Complex.add_re]
  ring

lemma little (a b c : ℝ) :
    pair (tile a b c c) (tile a b c c) = a^2 + b^2 + 2*c^2 := by
  simp [pair, trace, Matrix.diag, Matrix.mul_apply, tile]
  ring

omit [DecidableEq n] in
lemma sides {A B C : Mat} (h : (fromBlocks A C Cᴴ B).PosSemidef) :
    (both A B).PosSemidef := by
  have l : A.PosSemidef := h.submatrix Sum.inl
  have r : B.PosSemidef := h.submatrix Sum.inr
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨herm l.1 r.1, fun z => ?_⟩
  rw [CornerGain.dot]
  exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp l).2 _)
    ((posSemidef_iff_dotProduct_mulVec.mp r).2 _)

theorem inequality [Nonempty n] {d : ℝ} (hd : 0 < d) {A B C : Mat}
    (h : (fromBlocks A C Cᴴ B).PosSemidef) :
    H (2*d) (fromBlocks A C Cᴴ B) ≤
      (H d A + H d B + 2*H d C)/2 + H 2 (small d A B C) := by
  have e : both A B + ends C Cᴴ = fromBlocks A C Cᴴ B := by
    simp [both, ends, fromBlocks_add]
  have k := ClosedGain.bound (C := C) hd (sides h) (e.symm ▸ h)
  rw [e, TraceTotal.split, TraceTotal.two] at k
  have s (X : Mat) : H d X = total X / d - BlockGain.g (size d X) := by
    rw [H, size_sq hd, mul_div_cancel_left₀ _ hd.ne']
    rfl
  have z : pair (fromBlocks A C Cᴴ B) (fromBlocks A C Cᴴ B) / (2*d) =
      (size d A ^ 2 + size d B ^ 2 + 2 * size d C ^ 2) / 2 := by
    rw [mass, size_sq hd A, size_sq hd B, size_sq hd C]
    field_simp
  rw [s A, s B, s C, H, z, small, H, little]
  have r := BlockGain.normalize (a := size d A) (b := size d B) (U := total A) (V := total B) hd k
  have cancel (x y : ℝ) : x + (y - x) = y := by ring
  rw [cancel, cancel] at r
  exact r

end BlockEntropy
#print axioms BlockEntropy.mass
#print axioms BlockEntropy.little
#print axioms BlockEntropy.sides
#print axioms BlockEntropy.inequality
