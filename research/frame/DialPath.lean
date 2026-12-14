import TracePath
import PowerShift

/- Use the same generator for the derivative and the entropy estimate.
   A basis is chosen separately at each time. Only the numbered
   eigenvalues have to be continuous. -/
noncomputable section
open Matrix Real Set Filter Topology AxesGain CornerAxes TraceTotal DialWeights
open TwoCopies ShiftedGain Crossing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace DialPath
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def seen (X : Mat) (U : unitary Mat) (x : n → ℝ) :=
  X.PosDef ∧ axes U X = diagR x ∧ ∀ i, 0 < x i

theorem atPower {X : Mat} {U : unitary Mat} {x : n → ℝ}
    (h : seen X U x) (v : ℝ) :
    (cfc (fun r : ℝ => r^v) X).trace.re / Fintype.card n = moment v x := by
  rw [← trace_axes U, rotate h.1.isHermitian U h.2.1, diagR, trace_diagonal, Complex.re_sum]
  simp only [moment, Function.comp_apply, Complex.ofReal_re,
    Real.rpow_def_of_pos (h.2.2 _), mul_comm v]

theorem rate {X : Mat} {U : unitary Mat} {x : n → ℝ}
    (h : seen X U x) (v : ℝ) (L : Mat → Mat) :
    (-L X * cfc (deriv (fun r : ℝ => r^v)) X).trace.re / Fintype.card n =
      v * drift L U x v := by
  have a : copy U x = X := by rw [copy, ← h.2.1, StarAlgEquiv.symm_apply_apply]
  have b : cfc (deriv (fun r : ℝ => r^v)) X = v • power U x (v-1) := by
    refine (axes U).injective ?_
    change axes U (cfc (deriv (fun r : ℝ => r^v)) X) = axes U (v • power U x (v-1))
    rw [rotate h.1.isHermitian U h.2.1, AxesGain.scale, power, copy,
      StarAlgEquiv.apply_symm_apply, diagR, diagR, ← diagonal_smul]
    congr 1
    funext i
    simp only [Function.comp_apply, (Real.hasDerivAt_rpow_const (p := v)
      (Or.inl (h.2.2 i).ne')).deriv, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  have c : (power U x (v-1))ᴴ = power U x (v-1) :=
    (copied U _ (fun i => (rpow_pos_of_pos (h.2.2 i) (v-1)).le)).1.isHermitian.eq
  rw [drift, ShiftedGain.pair, a, c, b, Matrix.mul_smul, trace_smul, Complex.smul_re,
    Matrix.neg_mul, trace_neg, Complex.neg_re, trace_mul_comm, smul_eq_mul]
  ring

theorem fixed {X : ℝ → Mat} {U : ℝ → unitary Mat} {x : ℝ → n → ℝ}
    {t : ℝ} {L : Mat → Mat} (h : ∀ᶠ r in 𝓝 t, seen (X r) (U r) (x r))
    (d : HasDerivAt X (-L (X t)) t) (v : ℝ) :
    HasDerivAt (fun r => moment v (x r)) (v * drift L (U t) (x t) v) t := by
  have hf : DifferentiableOn ℝ (fun r : ℝ => r ^ v) (Ioi 0) :=
    fun _ hr => (Real.hasDerivAt_rpow_const (p := v)
      (Or.inl (ne_of_gt hr))).differentiableAt.differentiableWithinAt
  rw [← rate h.self_of_nhds v L]
  apply ((TracePath.trace d (h.mono fun _ hr => hr.1) hf).div_const _).congr_of_eventuallyEq
  exact h.mono fun _ hr => (atPower hr v).symm

theorem moving {X : ℝ → Mat} {U : ℝ → unitary Mat} {x : ℝ → n → ℝ}
    {t : ℝ} {L : Mat → Mat} (h : ∀ᶠ r in 𝓝 t, seen (X r) (U r) (x r))
    (d : HasDerivAt X (-L (X t)) t) (c : ∀ i, ContinuousAt (fun r => x r i) t)
    {v : ℝ → ℝ} {a : ℝ} (dv : HasDerivAt v a t) :
    HasDerivAt (fun r => moment (v r) (x r))
      (a * tilt (v t) (x t) + v t * drift L (U t) (x t) (v t)) t := by
  have b := (PowerShift.moving dv c h.self_of_nhds.2.2).add (fixed h d (v t))
  simpa only [Pi.add_def, sub_add_cancel] using b

end DialPath
#print axioms DialPath.atPower
#print axioms DialPath.rate
#print axioms DialPath.fixed
#print axioms DialPath.moving
