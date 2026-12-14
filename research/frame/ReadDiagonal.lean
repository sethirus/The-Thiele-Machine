import ReadPower
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/- For powers below one, reading only the diagonal increases the power
   sum. This is ordinary scalar concavity on the squared overlaps. -/
noncomputable section
open Matrix Real Finset AxesGain CornerAxes WireGauge ReadPower TestAxes CrossGain
open scoped MatrixOrder ComplexOrder
namespace ReadDiagonal
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] in
theorem concave {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (w x : n → ℝ)
    (p : ∀ i, 0 ≤ w i) (m : ∑ i, w i = 1) (a : ∀ i, 0 ≤ x i) :
    ∑ i, w i * x i ^ r ≤ (∑ i, w i * x i) ^ r := by
  exact (Real.concaveOn_rpow lo hi).le_map_sum (fun i _ => p i) m (fun i _ => a i)

theorem diag {X : Mat} (h : X.PosSemidef) (i : n) :
    (X i i).re = ∑ j, z 1 h.isHermitian.eigenvectorUnitary i j * h.isHermitian.eigenvalues j := by
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have e : X = (U : Mat) * diagR x * (U : Mat)ᴴ := by
    simpa only [U,x,diagR,Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      h.isHermitian.spectral_theorem
  conv_lhs => rw [e]
  rw [Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  change _ = z 1 U i j * x j
  simp only [z,cross,show ((1 : unitary Mat) : Mat) = 1 from rfl,star_one,
    Matrix.one_mul,diagR,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
  rw [mul_right_comm,Complex.mul_conj']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem spread {X : Mat} (h : X.PosSemidef) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    power X r ≤ ∑ i, (X i i).re ^ r := by
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  rw [spectral h]
  calc
    _ = ∑ i, ∑ j, z 1 U i j * x j ^ r := by
      rw [sum_comm]
      simp only [← sum_mul, cols, one_mul, x]
    _ ≤ _ := sum_le_sum fun i _ => by
      rw [diag h i]
      exact concave lo hi _ _ (fun _ => Complex.normSq_nonneg _) (rows _ _ _) h.eigenvalues_nonneg

end ReadDiagonal
#print axioms ReadDiagonal.concave
#print axioms ReadDiagonal.diag
#print axioms ReadDiagonal.spread
