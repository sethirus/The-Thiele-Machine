import SignalStates

/- Read the adjoint estimate on the state side instead. The conjugate
   powers used between deliveries are positive, including on singular states. -/
noncomputable section
open Real Matrix Finset Filter WireGauge WireNoise AxesGain CornerAxes ClosedGain
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator
namespace ReadPower
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def power (X : Mat) (r : ℝ) := (cfc (fun z : ℝ => |z| ^ r) X).trace.re

theorem table {X : Mat} (h : X.IsHermitian) {U : unitary Mat} {x : n → ℝ}
    (a : axes U X = diagR x) (r : ℝ) :
    power X r = ∑ i, |x i| ^ r := by
  rw [power, ← trace_axes U, TraceTotal.rotate h U a, diagR, trace_diagonal, Complex.re_sum]
  simp

theorem spectral {X : Mat} (h : X.PosSemidef) (r : ℝ) :
    power X r = ∑ i, h.isHermitian.eigenvalues i ^ r := by
  rw [table h.isHermitian (axesOf h.isHermitian)]
  simp only [abs_of_nonneg (h.eigenvalues_nonneg _)]

theorem nonneg {X : Mat} (h : X.PosSemidef) (r : ℝ) : 0 ≤ power X r := by
  rw [spectral h]
  exact sum_nonneg fun i _ => rpow_nonneg (h.eigenvalues_nonneg i) _

theorem rotate {X : Mat} (h : X.IsHermitian) (U : unitary Mat) (r : ℝ) :
    power ((U : Mat) * X * (U : Mat)ᴴ) r = power X r := by
  let V := h.eigenvectorUnitary
  have e : axes (U*V) ((U : Mat) * X * (U : Mat)ᴴ) = diagR h.eigenvalues := by
    rw [← axesOf h]
    rw [axes, axes, Unitary.conjStarAlgAut_symm_apply, Unitary.conjStarAlgAut_symm_apply,
      show ((U*V : unitary Mat) : Mat) = (U : Mat) * (V : Mat) from rfl,
      Matrix.star_mul, ← Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Mat)) (U : Mat), U.property.1, Matrix.one_mul,
      ← Matrix.mul_assoc (star (U : Mat)) (U : Mat), U.property.1, Matrix.one_mul]
  have herm : ((U : Mat) * X * (U : Mat)ᴴ).IsHermitian := by
    simp [Matrix.IsHermitian,h.eq,Matrix.mul_assoc]
  rw [table herm e, table h (axesOf h)]

theorem weather (k : ℕ) {X : Table k} (x : X.PosSemidef) {q r : ℝ}
    (a : 0 < q) (b : q ≤ 1) (l : r < 1) (p : 0 < 1-(1-r)/q^2) :
    gauge X r ≤ gauge (noise k q X) (1-(1-r)/q^2) := by
  have v : 0 < r := by
    have m := (div_lt_iff₀ (sq_pos_of_pos a)).mp (sub_pos.mp p)
    nlinarith
  have y := WashLimits.positive (actual k) x a.le b
  have eq (t : ℝ) : noise k q (shift X t) = shift (noise k q X) t := by
    have law := (WashProduct.laws (actual k)).2 q
    have sc : (t : ℂ) • (1 : Table k) = t • (1 : Table k) := by
      ext; simp [Complex.real_smul]
    rw [shift,shift,sc,law.sum,law.scale, SignalSigns.unital (actual k)]
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ),
      gauge (shift X t) r ≤ gauge (shift (noise k q X) t) (1-(1-r)/q^2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have u := shifted x ht
    rw [← eq, agrees u v.ne', agrees (WashProduct.strict (actual k) u a b) p.ne']
    exact WireBounds.reverse k u a b l
  have g := le_of_tendsto_of_tendsto
    ((WireGauge.continuous x.isHermitian v).continuousWithinAt.tendsto)
    ((WireGauge.continuous y.isHermitian p).continuousWithinAt.tendsto) e
  simpa only [shift, Complex.ofReal_zero, zero_smul, add_zero] using g

end ReadPower
#print axioms ReadPower.table
#print axioms ReadPower.spectral
#print axioms ReadPower.nonneg
#print axioms ReadPower.rotate
#print axioms ReadPower.weather
