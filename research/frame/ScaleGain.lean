import SliceGain

/- Rescale by a common positive number. The two diagonalizations may
   order equal eigenvalues differently. Work in both bases at once. -/
noncomputable section
open Matrix AxesGain CrossGain SignGain TaylorGain
open scoped ComplexOrder MatrixOrder
namespace ScaleGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

lemma scalar {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    g (c*x) = c^2 * g x + g c * x^2 := by
  unfold g
  rw [Real.log_mul hc.ne' hx.ne']
  ring

lemma undo (U V : unitary Mat) (A : Mat) :
    (U : Mat) * cross U V A * (star V : Mat) = A := by
  unfold cross
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, U.property.2, Matrix.one_mul,
      Matrix.mul_assoc, V.property.2, Matrix.mul_one]

theorem scale_fn {c : ℝ} (hc : 0 < c) {X Y : Mat} (hx : X.PosDef)
    (hy : Y.PosDef) (e : Y = (c : ℂ) • X) :
    applyFn hy g = (c : ℂ)^2 • applyFn hx g + (g c : ℂ) • (X * X) := by
  let U := basis hy
  let V := basis hx
  have inj : Function.Injective (cross U V) := Function.LeftInverse.injective
    (g := fun A => (U : Mat) * A * (star V : Mat)) (undo U V)
  have yy := CrossGain.left U V Y 1
  have xx := CrossGain.right U V 1 X
  rw [Matrix.mul_one, show axes U Y = _ from spectrum hy] at yy
  rw [Matrix.one_mul, show axes V X = _ from spectrum hx] at xx
  have sm (a : ℂ) (A : Mat) : cross U V (a • A) = a • cross U V A := by
    simp [cross]
  have eq : cross U V Y = (c : ℂ) • cross U V X := congrArg (cross U V) e |>.trans (sm c X)
  rw [yy, xx] at eq
  apply inj
  rw [show ∀ A B, cross U V (A+B) = cross U V A + cross U V B from
    fun A B => by simp [cross, Matrix.mul_add, Matrix.add_mul], sm, sm,
    CrossGain.right U V X X, xx, show axes V X = _ from spectrum hx]
  ext i j
  have k := congrArg (fun A : Mat => A i j) eq
  dsimp only at k
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_diagonal] at k
  rw [onLeft hy V, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, onRight hx U, mul_diagonal, mul_diagonal]
  by_cases z : cross U V 1 i j = 0
  · simp only [U,V] at z
    simp [U,V,z]
  have p : hy.1.eigenvalues i = c * hx.1.eigenvalues j := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    exact mul_right_cancel₀ z (k.trans (by ring))
  rw [p, scalar hc (hx.eigenvalues_pos j)]
  push_cast
  change _ * cross U V 1 i j = _
  unfold U V
  ring

theorem scale {c : ℝ} (hc : 0 < c) {X Y : Mat} (hx : X.PosDef)
    (hy : Y.PosDef) (e : Y = (c : ℂ) • X) :
    G hy = c^2 * G hx + g c * (X * X).trace.re := by
  unfold G
  rw [scale_fn hc hx hy e, trace_add, trace_smul, trace_smul, ← Complex.ofReal_pow]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

open SliceGain

lemma square (a b : ℂ) :
    ((tile a b 1 1 * tile a b 1 1).trace).re -
    ((tile a b 0 0 * tile a b 0 0).trace).re = 2 := by
  simp [tile, Matrix.trace, Matrix.mul_apply]
  ring

theorem corner {a b : ℂ} {c : ℝ} (hc : 0 < c)
    (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef)
    (u : (tile (a/c) (b/c) 0 0).PosDef) (v : (tile (a/c) (b/c) 1 1).PosDef) :
    G q - G p = c^2 * (G v - G u) + 2 * g c := by
  have ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have E : tile a b 0 0 = (c : ℂ) • tile (a/c) (b/c) 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [tile] <;> field_simp
  have F : tile a b c c = (c : ℂ) • tile (a/c) (b/c) 1 1 := by
    ext i j
    cases i <;> cases j <;> simp [tile] <;> field_simp
  rw [scale hc u p E, scale hc v q F]
  linear_combination g c * square (a/c) (b/c)

theorem normalized {a b : ℂ} {c : ℝ} (hc : 0 < c)
    (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef) :
    ∃ (u : (tile (a/c) (b/c) 0 0).PosDef) (v : (tile (a/c) (b/c) 1 1).PosDef),
      G q - G p = c^2 * (G v - G u) + 2 * g c := by
  have ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h : 0 < (c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_lt_real.mpr (inv_pos.mpr hc)
  have E : (c : ℂ)⁻¹ • tile a b 0 0 = tile (a/c) (b/c) 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [tile, div_eq_mul_inv, mul_comm]
  have F : (c : ℂ)⁻¹ • tile a b c c = tile (a/c) (b/c) 1 1 := by
    ext i j
    cases i <;> cases j <;> simp [tile, div_eq_mul_inv, mul_comm, ne]
  have u := p.smul h
  have v := q.smul h
  rw [E] at u
  rw [F] at v
  exact ⟨u, v, corner hc p q u v⟩

end ScaleGain

#print axioms ScaleGain.scalar
#print axioms ScaleGain.undo
#print axioms ScaleGain.scale_fn
#print axioms ScaleGain.scale

#print axioms ScaleGain.square
#print axioms ScaleGain.corner
#print axioms ScaleGain.normalized
