import DialWeights

/- Freeze the axes at the first snapshot. In row i, subtraction of
   the old matrix acts as subtraction of its scalar eigenvalue. -/
noncomputable section
open Matrix AxesGain CornerAxes TraceTotal Set Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TraceSecant
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem step {Y : Mat} (hy : Y.PosDef) (f : ℝ → ℝ) (a : ℝ) :
    cfc f Y - (f a : ℂ) • (1 : Mat) =
      (Y - (a : ℂ) • (1 : Mat)) * cfc (dslope f a) Y := by
  apply (axes (basis hy)).injective
  change axes (basis hy) (cfc f Y - (f a : ℂ) • (1 : Mat)) =
    axes (basis hy) ((Y - (a : ℂ) • (1 : Mat)) * cfc (dslope f a) Y)
  have s : axes (basis hy) Y = diagR hy.isHermitian.eigenvalues := spectrum hy
  rw [map_sub, map_mul, map_sub, map_smul, map_smul, map_one,
      rotate hy.isHermitian _ s, rotate hy.isHermitian _ s, s]
  simp only [diagR, smul_one_eq_diagonal, diagonal_sub, diagonal_mul_diagonal]
  congr 1
  funext i
  simpa only [smul_eq_mul, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sub]
    using congrArg Complex.ofReal (sub_smul_dslope f a (hy.isHermitian.eigenvalues i)).symm

theorem row {X Y : Mat} (hx : X.PosDef) (hy : Y.PosDef) (U : unitary Mat)
    {x : n → ℝ} (e : axes U X = diagR x) (f : ℝ → ℝ) (i : n) :
    axes U (cfc f Y - cfc f X) i i =
      axes U ((Y-X) * cfc (dslope f (x i)) Y) i i := by
  have h := congrArg (fun M : Mat => axes U M i i) (step hy f (x i))
  simp only [map_sub, map_smul, map_one, map_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, mul_one, smul_eq_mul] at h
  simpa only [map_sub, map_mul, rotate hx.isHermitian U e, e, Matrix.sub_mul,
    Matrix.sub_apply, diagR, diagonal_apply_eq, diagonal_mul, Function.comp_apply] using h

theorem limit {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun X : Mat => cfc f X) {X | X.PosDef} := by
  letI : CStarAlgebra Mat := {}
  refine ContinuousOn.cfc_of_mem_nhdsSet (a := id) f
    (isOpen_Ioi.mem_nhdsSet.mpr ?_) continuousOn_id (fun X h => Matrix.PosDef.isHermitian h) hf
  intro a ha
  obtain ⟨X,hX,ha⟩ := mem_iUnion₂.mp ha
  exact (Matrix.PosDef.isStrictlyPositive hX).spectrum_pos ha

theorem secant {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (dslope f a) (Ioi 0) := by
  intro b hb
  apply ContinuousAt.continuousWithinAt
  by_cases e : b = a
  · rw [e, continuousAt_dslope_same]
    exact hf.differentiableAt (isOpen_Ioi.mem_nhds ha)
  rw [continuousAt_dslope_of_ne e]
  exact (hf.differentiableAt (isOpen_Ioi.mem_nhds hb)).continuousAt

end TraceSecant
#print axioms TraceSecant.step
#print axioms TraceSecant.row
#print axioms TraceSecant.limit
#print axioms TraceSecant.secant
