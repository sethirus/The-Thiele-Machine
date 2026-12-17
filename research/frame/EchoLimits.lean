import CollectiveTrial
import WeakRate

noncomputable section
open Real Filter CollectiveOptimum
open scoped Topology
namespace EchoLimits

def coefficient (family : ℕ → ℕ → Prop) (ε x : ℝ) : ℝ :=
  limUnder atTop (CollectiveRate.rate (optimum family (√(1-x)) ε))

theorem both {ε : ℝ} (ep : 0 < ε) (small : ε < 1) :
    Tendsto (fun x : ℝ => x * coefficient (fun _ _ => True) ε x / (-log x))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => x * coefficient (fun k m => m = oddWidth k) ε x / (-log x))
      (𝓝[>] 0) (𝓝 1) := by
  have equal : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      coefficient (fun _ _ => True) ε x = WeakRate.rate (1-x) ∧
      coefficient (fun k m => m = oddWidth k) ε x = WeakRate.rate (1-x) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x pos low
    change 0 < x at pos
    change x < 1 at low
    have eq := Real.sq_sqrt (sub_nonneg.mpr low.le)
    have p := Real.sqrt_pos.2 (sub_pos.mpr low)
    have h := CollectiveTrial.rates p (by nlinarith) ep small
    rw [eq] at h
    exact ⟨h.1.limUnder_eq, h.2.limUnder_eq⟩
  constructor
  · apply WeakRate.weak.congr'
    filter_upwards [equal] with x hx
    rw [hx.1]
  · apply WeakRate.weak.congr'
    filter_upwards [equal] with x hx
    rw [hx.2]

-- Compare the upper coefficient of Theorem 1(i) of the December draft
-- with the optimum. x = 1 - q². Both coefficients use base two.
def earlier (x : ℝ) : ℝ := (1-x) / x^2

theorem strict {ε x : ℝ} (ep : 0 < ε) (small : ε < 1) (pos : 0 < x) (low : x < 1) :
    coefficient (fun _ _ => True) ε x < earlier x ∧
    coefficient (fun k m => m = oddWidth k) ε x < earlier x := by
  have eq := Real.sq_sqrt (sub_nonneg.mpr low.le)
  have p := Real.sqrt_pos.2 (sub_pos.mpr low)
  have h := CollectiveTrial.rates p (by nlinarith) ep small
  rw [eq] at h
  have less := AgeSeries.improves (sub_pos.mpr low) (sub_lt_self 1 pos)
  rw [sub_sub_cancel] at less
  unfold coefficient
  rw [h.1.limUnder_eq, h.2.limUnder_eq]
  exact ⟨less, less⟩

private theorem quotient {f : ℝ → ℝ}
    (r : Tendsto (fun x : ℝ => x * f x / (-log x)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun x => earlier x / f x) (𝓝[>] 0) atTop := by
  have small : Tendsto (fun x : ℝ => x * (-log x)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [rpow_one, neg_zero, mul_neg, mul_comm] using
        (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x pos low
      exact mul_pos pos (neg_pos.mpr (log_neg pos low))
  have h : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0))
  have p := (h.div r one_ne_zero).pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp small)
  refine p.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x pos low
  change 0 < x at pos
  change x < 1 at low
  have nz := (log_neg pos low).ne
  change (1-x) / (x * f x / (-log x)) * (x * (-log x))⁻¹ = earlier x / f x
  unfold earlier
  by_cases hf : f x = 0
  · simp [hf]
  field_simp

theorem unbounded {ε : ℝ} (ep : 0 < ε) (small : ε < 1) :
    Tendsto (fun x => earlier x / coefficient (fun _ _ => True) ε x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x => earlier x / coefficient (fun k m => m = oddWidth k) ε x) (𝓝[>] 0) atTop :=
  ⟨quotient (both ep small).1, quotient (both ep small).2⟩

end EchoLimits

-- Check the actual dependency path from the device optimum to the shared
-- budget inequality, including the lower construction and the order of limits.
open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``EchoLimits.both).run env).run {}
  for dependency in [``CollectiveTrial.rates, ``CollectiveTrial.trial,
      ``CollectiveOptimum.attained, ``CollectiveOptimum.atOptimum,
      ``BackwardsRead.blocks, ``TwoBudgets.logarithmic, ``WeakRate.weak] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
  let (_, strict) := ((CollectAxioms.collect ``EchoLimits.strict).run env).run {}
  for dependency in [``CollectiveTrial.rates, ``AgeSeries.improves] do
    unless strict.visited.contains dependency do
      throwError "missing strict improvement step {dependency}"
  let (_, ratio) := ((CollectAxioms.collect ``EchoLimits.unbounded).run env).run {}
  unless ratio.visited.contains ``EchoLimits.both do
    throwError "missing optimum comparison at weak noise"
#print axioms EchoLimits.both
#print axioms EchoLimits.strict
#print axioms EchoLimits.unbounded
