import ReadDiscard

/- An allowance controls the whole incoming state, not only the sign
   ultimately selected by the test. This lets it be used before that
   test is known. Costs are in natural logarithms. -/
noncomputable section
open Matrix Real Finset ReadPower WireGauge AxesGain CornerAxes SignalPort AgeState
open scoped MatrixOrder ComplexOrder
namespace ReadAllowance
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
local notation "Mat" => Matrix n n ℂ

def Pays (D : Mat → Mat) (r c : ℝ) : Prop :=
  ∀ {X : Mat}, X.PosSemidef → exp (-c) * gauge X r ≤ gauge (D X) r

theorem gaugePos {X : Mat} (x : X.PosSemidef) (r : ℝ) : 0 ≤ gauge X r :=
  rpow_nonneg (div_nonneg (nonneg x _) (by positivity)) _

theorem more {D : Mat → Mat} {r c d : ℝ} (h : Pays D r c) (l : c ≤ d) : Pays D r d := by
  intro X x
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg l)) (gaugePos x r)).trans (h x)

theorem reindex (e : m ≃ n) {X : Mat} (x : X.PosSemidef) (r : ℝ) :
    gauge (X.submatrix e e) r = gauge X r := by
  let U := x.isHermitian.eigenvectorUnitary
  let V : unitary (Matrix m m ℂ) := ⟨(U : Mat).submatrix e e,by
    constructor <;> rw [Matrix.star_eq_conjTranspose,conjTranspose_submatrix,
      submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose]
    · rw [U.property.1,submatrix_one_equiv]
    · rw [U.property.2,submatrix_one_equiv]⟩
  have a : axes V (X.submatrix e e) = diagR (fun i => x.isHermitian.eigenvalues (e i)) := by
    have b := congrArg (fun Y : Mat => Y.submatrix e e) (axesOf x.isHermitian)
    simp only [axes,Unitary.conjStarAlgAut_symm_apply,Matrix.star_eq_conjTranspose,diagR,
      submatrix_diagonal_equiv] at b
    simp only [axes,Unitary.conjStarAlgAut_symm_apply,Matrix.star_eq_conjTranspose,V,
      conjTranspose_submatrix,submatrix_mul_equiv]
    exact b
  have z : power (X.submatrix e e) r = power X r := by
    rw [table (x.submatrix e).isHermitian a,table x.isHermitian (axesOf x.isHermitian)]
    exact e.sum_comp (fun i => |x.isHermitian.eigenvalues i| ^ r)
  change (power (X.submatrix e e) r / (Fintype.card m : ℝ)) ^ (1/r) = (power X r / (Fintype.card n : ℝ)) ^ (1/r)
  rw [z,Fintype.card_congr e]

theorem move (e : m ≃ n) {D : Matrix m m ℂ → Matrix m m ℂ} {b r c : ℝ}
    (d : SignalDelivery.Delivery D b) (h : Pays D r c) :
    Pays (fun X : Mat => (D (X.submatrix e e)).submatrix e.symm e.symm) r c := by
  intro X x
  rw [reindex e.symm (d.pos (x.submatrix e)), ← reindex e x]
  exact h (x.submatrix e)

theorem total {D : Mat} (d : density D) {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    1 ≤ power D r := by
  let w := d.1.isHermitian.eigenvalues
  have s : ∑ i, w i = 1 := by
    have t := trace_axes d.1.isHermitian.eigenvectorUnitary D
    rw [axesOf d.1.isHermitian, diagR, trace_diagonal] at t
    exact_mod_cast (t.trans d.2)
  rw [spectral d.1]
  have z (i : n) : 0 ≤ w i := d.1.eigenvalues_nonneg i
  have l (i : n) : w i ≤ 1 := (single_le_sum (f := w) (fun j _ => z j) (mem_univ i)).trans_eq s
  calc
    1 = ∑ i, w i := s.symm
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' (z i) (l i) lo.le hi.le

end ReadAllowance
#print axioms ReadAllowance.gaugePos
#print axioms ReadAllowance.more
#print axioms ReadAllowance.reindex
#print axioms ReadAllowance.move
#print axioms ReadAllowance.total
