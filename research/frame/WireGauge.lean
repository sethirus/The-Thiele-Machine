import WireBounds

/- The reading on a signed input uses absolute eigenvalues. Express it
   by a continuous matrix function for the limit at a singular input. -/
noncomputable section
open Matrix Real AxesGain CornerAxes TraceTotal ShiftedGain ClosedGain
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace WireGauge
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def gauge (X : Mat) (p : ℝ) :=
  ((cfc (fun z : ℝ => |z| ^ p) X).trace.re / Fintype.card n) ^ (1/p)

lemma axesOf {X : Mat} (h : X.IsHermitian) :
    axes h.eigenvectorUnitary X = diagR h.eigenvalues := by
  have e := congrArg (axes h.eigenvectorUnitary) h.spectral_theorem
  unfold axes at e ⊢
  rw [StarAlgEquiv.symm_apply_apply] at e
  exact e

theorem read {X : Mat} (h : X.IsHermitian) (p : ℝ) :
    gauge X p = TwoDials.mean (fun i => |h.eigenvalues i|) p := by
  rw [gauge, ← trace_axes h.eigenvectorUnitary, rotate h _ (axesOf h),
    diagR, trace_diagonal, Complex.re_sum]
  simp only [Function.comp_apply, Complex.ofReal_re, TwoDials.mean]

theorem nonnegative {X : Mat} (h : X.PosSemidef) (p : ℝ) :
    gauge X p = TwoDials.mean h.isHermitian.eigenvalues p := by
  rw [read h.isHermitian]
  simp only [abs_of_nonneg (h.eigenvalues_nonneg _)]

theorem agrees [Nonempty n] {X : Mat} (h : X.PosDef) {p : ℝ} (hp : p ≠ 0) :
    gauge X p = WireBounds.value X p := by
  rw [nonnegative h.posSemidef, WireBounds.mean h hp]

theorem two {X : Mat} (h : X.IsHermitian) :
    gauge X 2 = size (Fintype.card n) X := by
  rw [read h, TwoDials.mean, size, ← preserve h.eigenvectorUnitary,
      axesOf h, norm_sq, sqrt_eq_rpow]
  simp only [Real.rpow_two, sq_abs]

theorem continuous {X : Mat} (h : X.IsHermitian) {p : ℝ} (hp : 0 < p) :
    Continuous (fun t => gauge (shift X t) p) := by
  letI : CStarAlgebra Mat := {}
  have herm (t : ℝ) : (shift X t).IsHermitian := by
    simp [shift, Matrix.IsHermitian, h.eq]
  have f : Continuous (fun z : ℝ => |z| ^ p) :=
    (Real.continuous_rpow_const hp.le).comp continuous_abs
  have c : Continuous (fun t => cfc (fun z : ℝ => |z| ^ p) (shift X t)) :=
    (cont_shift X).cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem herm f.continuousOn
  exact (Real.continuous_rpow_const (one_div_pos.mpr hp).le).comp
    ((Complex.continuous_re.comp c.matrix_trace).div_const _)

end WireGauge
#print axioms WireGauge.axesOf
#print axioms WireGauge.read
#print axioms WireGauge.nonnegative
#print axioms WireGauge.agrees
#print axioms WireGauge.two
#print axioms WireGauge.continuous
