import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory intervalIntegral
open Filter Topology
namespace Escape

/- Left reflecting endpoint l, right absorbing endpoint b.
   This is a statement about the passage-time integral under those
   boundary conditions. It does not postulate a microscopic dynamics. -/
noncomputable def waitTime (U : ℝ → ℝ) (β D l x b : ℝ) : ℝ :=
  (∫ y in x..b, Real.exp (β * U y) *
    (∫ z in l..y, Real.exp (-(β * U z)))) / D

theorem positiveWait {U : ℝ → ℝ} (h : Continuous U) {β D l x b : ℝ}
    (hd : 0 < D) (hl : l ≤ x) (hx : x < b) : 0 < waitTime U β D l x b := by
  have inner : Continuous (fun z => Real.exp (-(β * U z))) :=
    (continuous_const.mul h).neg.rexp
  have prim := continuous_primitive (fun a b => inner.intervalIntegrable a b (μ := volume)) l
  have outer : Continuous (fun y => Real.exp (β * U y)) := (continuous_const.mul h).rexp
  apply div_pos _ hd
  refine intervalIntegral_pos_of_pos_on ((outer.mul prim).intervalIntegrable x b) ?_ hx
  intro y hy
  exact mul_pos (Real.exp_pos _) (intervalIntegral_pos_of_pos
    (inner.intervalIntegrable l y) (fun _ => Real.exp_pos _) (hl.trans_lt hy.1))

theorem positiveRate {U : ℝ → ℝ} (h : Continuous U) {β D l x b : ℝ}
    (hd : 0 < D) (hl : l ≤ x) (hx : x < b) : 0 < (waitTime U β D l x b)⁻¹ :=
  inv_pos.mpr (positiveWait h hd hl hx)

noncomputable def leading (prefactor q : ℝ) := prefactor * Real.exp (-q)

theorem nonzero {p : ℝ} (hp : 0 < p) (q : ℝ) : 0 < leading p q :=
  mul_pos hp (Real.exp_pos _)

theorem small (p : ℝ) : Tendsto (leading p) atTop (𝓝 0) := by
  simpa [leading] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul p

theorem highFriction {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ) (q : ℝ) :
    0 < leading (Real.sqrt (a*b) / (2 * Real.pi * γ)) q :=
  nonzero (div_pos (Real.sqrt_pos.2 (mul_pos ha hb))
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) hg)) q

end Escape
#print axioms Escape.positiveWait
#print axioms Escape.positiveRate
#print axioms Escape.nonzero
#print axioms Escape.small
#print axioms Escape.highFriction
