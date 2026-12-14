import SignGain

/- A rectangular map can identify one invariant summand. Applying a
   scalar function to each spectrum preserves this intertwining relation. -/
noncomputable section
open Matrix AxesGain CrossGain SignGain
open scoped ComplexOrder MatrixOrder
namespace TransportGain
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem intertwine {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hx : X.PosDef) (hy : Y.PosDef)
    (M : Matrix m n ℂ) (e : X * M = M * Y) (f : ℝ → ℝ) :
    applyFn hx f * M = M * applyFn hy f := by
  let U := basis hx
  let V := basis hy
  let R := fun A : Matrix m n ℂ => (star U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)
  have left : ∀ A : Matrix m m ℂ, R (A*M) = axes U A * R M := by
    intro A
    simp only [R, axes, Unitary.conjStarAlgAut_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix m m ℂ) (star U : Matrix m m ℂ), U.property.2,
      Matrix.one_mul]
  have right : ∀ A : Matrix n n ℂ, R (M*A) = R M * axes V A := by
    intro A
    simp only [R, axes, Unitary.conjStarAlgAut_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix n n ℂ) (star V : Matrix n n ℂ), V.property.2,
      Matrix.one_mul]
  have undo : ∀ A, (U : Matrix m m ℂ) * R A * (star V : Matrix n n ℂ) = A := by
    intro A
    unfold R
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, U.property.2, Matrix.one_mul,
      Matrix.mul_assoc, V.property.2, Matrix.mul_one]
  have inj : Function.Injective R := Function.LeftInverse.injective
    (g := fun A => (U : Matrix m m ℂ) * A * (star V : Matrix n n ℂ)) undo
  have h := congrArg R e
  rw [left, right, show axes U X = _ from spectrum hx,
    show axes V Y = _ from spectrum hy] at h
  apply inj
  rw [left, right]
  unfold U V applyFn
  rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  ext i j
  have k := congrArg (fun A : Matrix m n ℂ => A i j) h
  dsimp only at k
  rw [diagonal_mul, mul_diagonal, mul_comm _ (hy.1.eigenvalues j : ℂ)] at k
  rw [diagonal_mul, mul_diagonal, mul_comm _ (f (hy.1.eigenvalues j) : ℂ)]
  by_cases z : R M i j = 0
  · rw [z, mul_zero, mul_zero]
  rw [Complex.ofReal_injective (mul_right_cancel₀ z k)]

local notation "Mat" => Matrix n n ℂ

theorem positive (U : unitary Mat) {X : Mat} (hx : X.PosDef) : (axes U X).PosDef := by
  rw [axes, Unitary.conjStarAlgAut_symm_apply]
  have u : IsUnit (U : Mat) := ⟨⟨_, _, U.property.2, U.property.1⟩, rfl⟩
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff u).mpr hx

theorem same (U : unitary Mat) {X Y : Mat} (hx : X.PosDef) (hy : Y.PosDef)
    (e : axes U X = Y) : G hy = G hx := by
  have h : X * (U : Mat) = (U : Mat) * Y := by
    rw [← e, axes, Unitary.conjStarAlgAut_symm_apply, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, U.property.2, Matrix.one_mul]
  have p := intertwine hx hy U h TaylorGain.g
  have z : axes U (applyFn hx TaylorGain.g) = applyFn hy TaylorGain.g := by
    rw [axes, Unitary.conjStarAlgAut_symm_apply, Matrix.mul_assoc, p,
      ← Matrix.mul_assoc, U.property.1, Matrix.one_mul]
  rw [G, G, ← z, trace_axes]

#print axioms intertwine
#print axioms positive
#print axioms same
end TransportGain
