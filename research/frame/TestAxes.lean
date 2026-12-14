import WirePath
import TwoDials

/- A and B need not commute. Their two lists of eigenvalues are
   paired by the squared entries of the actual change of basis. -/
noncomputable section
open Matrix AxesGain CrossGain CornerAxes ShiftedGain
open scoped MatrixOrder ComplexOrder
namespace TestAxes
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def z (U V : unitary Mat) (i j : n) := Complex.normSq (cross U V 1 i j)

theorem rows (U V : unitary Mat) (i : n) : ∑ j, z U V i j = 1 := by
  have e : cross U V 1 * (cross U V 1)ᴴ = 1 := by
    simp only [cross, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.star_mul,
      star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Mat), V.property.2, Matrix.one_mul, U.property.1]
  have l := congrArg (fun T : Mat => (T i i).re) e
  simpa [z, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Complex.normSq_apply] using l

theorem cols (U V : unitary Mat) (j : n) : ∑ i, z U V i j = 1 := by
  have e : (cross U V 1)ᴴ * cross U V 1 = 1 := by
    simp only [cross, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.star_mul,
      star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat), U.property.2, Matrix.one_mul, V.property.1]
  have l := congrArg (fun T : Mat => (T j j).re) e
  simpa [z, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Complex.normSq_apply] using l

theorem read {A B : Mat} {U V : unitary Mat} {x y : n → ℝ}
    (a : axes U A = diagR x) (b : axes V B = diagR y) :
    pair A B = ∑ i, ∑ j, z U V i j * (y j * x i) := by
  have p := CrossGain.left U V A 1
  have q := CrossGain.right U V 1 B
  rw [Matrix.mul_one, a] at p
  rw [Matrix.one_mul, b] at q
  rw [← iso U V, p, q, AxesGain.split, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [diagR, diagonal_mul, mul_diagonal, z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem pairBound [Nonempty n] {A B : Mat} (a : A.PosDef) (b : B.PosDef)
    {r : ℝ} (pos : 0 < r) (lt : r < 1) :
    TwoDials.mean a.isHermitian.eigenvalues (-r/(1-r)) *
      TwoDials.mean b.isHermitian.eigenvalues r ≤ pair A B / Fintype.card n := by
  have u : axes (basis a) A = diagR a.isHermitian.eigenvalues := AxesGain.spectrum a
  have v : axes (basis b) B = diagR b.isHermitian.eigenvalues := AxesGain.spectrum b
  rw [read u v]
  exact TwoDials.pair pos lt _ _ _ (fun _ _ => Complex.normSq_nonneg _)
    a.eigenvalues_pos (fun j => (b.eigenvalues_pos j).le) (rows _ _) (cols _ _)

end TestAxes
#print axioms TestAxes.rows
#print axioms TestAxes.cols
#print axioms TestAxes.read
#print axioms TestAxes.pairBound
