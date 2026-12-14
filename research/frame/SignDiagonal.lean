import ReadDiagonal
import SignedReserve
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/- Work on the diagonal in the axes of the difference. This avoids
   assuming the positive part is below its parent in matrix order. -/
noncomputable section
open Matrix Real Finset AxesGain CornerAxes TestAxes ClosedGain WireGauge CrossGain
open scoped MatrixOrder ComplexOrder
namespace SignDiagonal
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def raw (X : Mat) := (cfc (fun t : ℝ => t * log t) X).trace.re

theorem table {X : Mat} (h : X.IsHermitian) {U : unitary Mat} {x : n → ℝ}
    (a : axes U X = diagR x) : raw X = ∑ i, x i * log (x i) := by
  rw [raw, ← trace_axes U, TraceTotal.rotate h U a, diagR, trace_diagonal, Complex.re_sum]
  simp

theorem spread {X : Mat} (h : X.PosSemidef) :
    (∑ i, (X i i).re * log (X i i).re) ≤ raw X := by
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  rw [table h.isHermitian (axesOf h.isHermitian)]
  calc
    _ ≤ ∑ i, ∑ j, z 1 U i j * (x j * log (x j)) := sum_le_sum fun i _ => by
      rw [ReadDiagonal.diag h i]
      exact Real.convexOn_mul_log.map_sum_le (w := z 1 U i) (p := x)
        (fun _ _ => Complex.normSq_nonneg _) (rows _ _ _) (fun j _ => h.eigenvalues_nonneg j)
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,cols,one_mul,x]

theorem basis {X : Mat} (h : X.PosSemidef) (U : unitary Mat) :
    (axes U X).PosSemidef ∧ raw (axes U X) = raw X := by
  have p : (axes U X).PosSemidef := by
    rw [axes, Unitary.conjStarAlgAut_symm_apply, Matrix.star_eq_conjTranspose]
    exact h.conjTranspose_mul_mul_same _
  let V := p.isHermitian.eigenvectorUnitary
  have eq : axes (U*V) X = diagR p.isHermitian.eigenvalues := by
    rw [← axesOf p.isHermitian]
    change axes (U*V) X = axes V (axes U X)
    simp only [axes, Unitary.conjStarAlgAut_symm_apply,
      show ((U*V : unitary Mat) : Mat) = (U : Mat) * (V : Mat) from rfl,
      Matrix.star_mul, Matrix.mul_assoc]
  exact ⟨p,(table p.isHermitian (axesOf p.isHermitian)).trans (table h.isHermitian eq).symm⟩

end SignDiagonal
#print axioms SignDiagonal.table
#print axioms SignDiagonal.spread
#print axioms SignDiagonal.basis
