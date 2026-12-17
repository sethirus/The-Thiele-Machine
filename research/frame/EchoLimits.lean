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
#print axioms EchoLimits.both
