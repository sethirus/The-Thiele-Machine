import TaylorGain

/- Two independent eigenbases. No common eigenvectors, gap between
   eigenvalues, or choice of continuously varying bases is required. -/
noncomputable section
open Matrix ShiftedGain AxesGain TaylorGain intervalIntegral
open scoped ComplexOrder MatrixOrder
namespace CrossGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def cross (U V : unitary Mat) (T : Mat) : Mat := (star U : Mat) * T * (V : Mat)

lemma iso (U V : unitary Mat) (A B : Mat) :
    pair (cross U V A) (cross U V B) = pair A B := by
  simp only [pair, cross, ← Matrix.star_eq_conjTranspose, Matrix.star_mul, star_star,
    Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (U : Mat) (star (U : Mat)), U.property.2, Matrix.one_mul]
  rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Mat), V.property.2, Matrix.mul_one]

lemma left (U V : unitary Mat) (A B : Mat) :
    cross U V (A * B) = axes U A * cross U V B := by
  simp only [axes, Unitary.conjStarAlgAut_symm_apply, cross, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Mat) (star U : Mat), U.property.2, Matrix.one_mul]

lemma right (U V : unitary Mat) (A B : Mat) :
    cross U V (A * B) = cross U V A * axes V B := by
  simp only [axes, Unitary.conjStarAlgAut_symm_apply, cross, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V : Mat) (star V : Mat), V.property.2, Matrix.one_mul]

variable {X Y : Matrix n n ℂ}

def applyFn (hx : X.PosDef) (f : ℝ → ℝ) : Mat :=
  (axes (basis hx)).symm (diagonal (fun k => (f (hx.1.eigenvalues k) : ℂ)))

lemma onLeft (hx : X.PosDef) (V : unitary Mat) (f : ℝ → ℝ) (i j : n) :
    cross (basis hx) V (applyFn hx f) i j =
      (f (hx.1.eigenvalues i) : ℂ) * cross (basis hx) V 1 i j := by
  have e := left (basis hx) V (applyFn hx f) 1
  rw [Matrix.mul_one, applyFn, StarAlgEquiv.apply_symm_apply] at e
  rw [applyFn, e, diagonal_mul]

lemma onRight (hy : Y.PosDef) (U : unitary Mat) (f : ℝ → ℝ) (i j : n) :
    cross U (basis hy) (applyFn hy f) i j =
      cross U (basis hy) 1 i j * (f (hy.1.eigenvalues j) : ℂ) := by
  have e := right U (basis hy) 1 (applyFn hy f)
  rw [Matrix.one_mul, applyFn, StarAlgEquiv.apply_symm_apply] at e
  rw [applyFn, e, mul_diagonal]

lemma delta (hx : X.PosDef) (hy : Y.PosDef) (i j : n) :
    cross (basis hx) (basis hy) (Y-X) i j =
      cross (basis hx) (basis hy) 1 i j *
      ((hy.1.eigenvalues j - hx.1.eigenvalues i : ℝ) : ℂ) := by
  have ex := left (basis hx) (basis hy) X 1
  have ey := right (basis hx) (basis hy) 1 Y
  rw [Matrix.mul_one, spectrum hx] at ex
  rw [Matrix.one_mul, spectrum hy] at ey
  have e : ∀ A B : Mat, cross (basis hx) (basis hy) (A - B) =
      cross (basis hx) (basis hy) A - cross (basis hx) (basis hy) B := by
    intros; simp only [cross, Matrix.mul_sub, Matrix.sub_mul]
  rw [e, Matrix.sub_apply, ex, ey, diagonal_mul, mul_diagonal, Complex.ofReal_sub]
  ring

lemma term (a : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (star a * (a * (g y : ℂ))).re - (star a * ((g x : ℂ) * a)).re -
    (star ((slope x : ℂ) * a) * (a * ((y-x : ℝ) : ℂ))).re =
    Complex.normSq (a * ((y-x : ℝ) : ℂ)) * ∫ s in (0:ℝ)..1, remainder x y s := by
  have e := congrArg (fun z => Complex.normSq a * z) (scalar hx hy)
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at e ⊢
  linarith only [e]

theorem trace_formula (hx : X.PosDef) (hy : Y.PosDef) :
    (applyFn hy g).trace.re - (applyFn hx g).trace.re - pair (applyFn hx slope) (Y-X) =
    ∑ p, weight (cross (basis hx) (basis hy) (Y-X)) p *
      ∫ s in (0:ℝ)..1, remainder (hx.1.eigenvalues p.1) (hy.1.eigenvalues p.2) s := by
  have e : ∀ Z : Mat, Z.trace.re = pair 1 Z := fun Z => by simp [pair]
  rw [e, e (applyFn hx g)]
  rw [← iso (basis hx) (basis hy) 1 (applyFn hy g), ← iso (basis hx) (basis hy) 1 (applyFn hx g),
    ← iso (basis hx) (basis hy) (applyFn hx slope) (Y-X)]
  simp only [AxesGain.split, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [weight, onLeft, onLeft, onRight, delta]
  exact term _ (hx.eigenvalues_pos _) (hy.eigenvalues_pos _)

#print axioms iso
#print axioms delta
#print axioms trace_formula
end CrossGain
