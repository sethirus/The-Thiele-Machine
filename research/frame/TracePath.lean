import TraceSecant

/- Differentiate a real trace without differentiating eigenvectors or
   even choosing a continuous basis. Repeated eigenvalues are allowed. -/
noncomputable section
open Matrix AxesGain CornerAxes TraceTotal TraceSecant Filter Topology Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TracePath
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def read (U : unitary Mat) (i : n) (M : Mat) := (axes U M i i).re

theorem entry {X : ℝ → Mat} {Y : Mat} {t : ℝ} {f : ℝ → ℝ}
    (d : HasDerivAt X Y t) (pos : ∀ᶠ r in 𝓝 t, Matrix.PosDef (X r))
    (hf : DifferentiableOn ℝ f (Ioi 0)) (U : unitary Mat) {x : n → ℝ}
    (e : axes U (X t) = diagR x) (i : n) (hi : 0 < x i) :
    HasDerivAt (fun r => read U i (cfc f (X r)))
      (read U i (Y * cfc (deriv f) (X t))) t := by
  have hp := Filter.Eventually.self_of_nhds pos
  let g := dslope f (x i)
  have lim : Tendsto (fun r => cfc g (X r)) (𝓝[≠] t) (𝓝 (cfc g (X t))) :=
    (TraceSecant.limit (TraceSecant.secant hf hi) (X t) hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.continuousWithinAt, pos.filter_mono
        nhdsWithin_le_nhds⟩)
  have cr : Continuous (read U i) := by
    have c : Continuous (axes U) := by
      simp only [axes]
      exact (continuous_const.mul continuous_id).mul continuous_const
    exact Complex.continuous_re.comp (c.matrix_elem i i)
  have endpt : read U i (Y * cfc (deriv f) (X t)) = read U i (Y * cfc g (X t)) := by
    simp only [read, map_mul, rotate hp.isHermitian U e, diagR, mul_diagonal,
      Function.comp_apply, g, dslope_same]
  rw [hasDerivAt_iff_tendsto_slope, endpt]
  refine ((cr.tendsto _).comp (d.tendsto_slope.mul lim)).congr' ?_
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds] with r hr
  simp only [Function.comp_apply, slope_def_module, read, Matrix.smul_mul,
    AxesGain.scale, Matrix.smul_apply, Complex.smul_re]
  rw [← Complex.sub_re, ← Matrix.sub_apply, ← map_sub, TraceSecant.row hp hr U e]

theorem trace {X : ℝ → Mat} {Y : Mat} {t : ℝ} {f : ℝ → ℝ}
    (d : HasDerivAt X Y t) (pos : ∀ᶠ r in 𝓝 t, Matrix.PosDef (X r))
    (hf : DifferentiableOn ℝ f (Ioi 0)) :
    HasDerivAt (fun r => (cfc f (X r)).trace.re)
      (Y * cfc (deriv f) (X t)).trace.re t := by
  have hp := Filter.Eventually.self_of_nhds pos
  let U := basis hp
  have e : axes U (X t) = diagR hp.isHermitian.eigenvalues := AxesGain.spectrum hp
  have eq (M : Mat) : M.trace.re = ∑ i, read U i M := by
    rw [← trace_axes U M, Matrix.trace, Complex.re_sum]
    rfl
  simp only [eq]
  exact HasDerivAt.fun_sum fun i _ => entry d pos hf U e i (hp.eigenvalues_pos i)

end TracePath
#print axioms TracePath.entry
#print axioms TracePath.trace
