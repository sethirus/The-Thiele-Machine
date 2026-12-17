import OverlapRate

namespace OverlapRate
open Real Filter Topology

-- The projection can lose h levels and add e places. Both costs matter.
theorem projectedLoss {s h e t u : ℕ} (hs : h ≤ s)
    (P : Price (2^(s-h)) (s+1+e) u) (hu : u ≤ t)
    {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1) :
    s * log ((2:ℝ)^(1+1/q)/r) ≤ log t + (h:ℝ) * log ((2:ℝ)^(1+1/q)/r) +
      ((h:ℝ) + e) * log r := by
  rw [show s+1+e = s-h+1+(h+e) by omega] at P
  have H := loss P hu hq hr root
  rw [Nat.cast_sub hs, Nat.cast_add] at H
  linarith

theorem projected {h e t : ℕ → ℕ} {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1)
    (route : ∀ᶠ s in atTop, h s ≤ s ∧ ∃ u, Price (2^(s-h s)) (s+1+e s) u ∧ u ≤ t s)
    (levels : Tendsto (fun s ↦ (h s:ℝ)/s) atTop (𝓝 0))
    (extra : Tendsto (fun s ↦ (e s:ℝ)/s) atTop (𝓝 0))
    {upper : ℕ → ℝ} (cap : ∀ᶠ s in atTop, log (t s) / s ≤ upper s)
    (penny : Tendsto upper atTop (𝓝 (log ((2:ℝ)^(1+1/q)/r)))) :
    Tendsto (fun s ↦ log (t s) / (s:ℝ)) atTop (𝓝 (log ((2:ℝ)^(1+1/q)/r))) := by
  let c := log ((2:ℝ)^(1+1/q)/r)
  have L := ((tendsto_const_nhds (x:=c)).sub (levels.mul_const c)).sub
    ((levels.add extra).mul_const (log r))
  simp only [zero_add, zero_mul, sub_zero] at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L penny _ cap
  filter_upwards [eventually_gt_atTop (0:ℕ), route] with s hs H
  obtain ⟨hs', u, P, U⟩ := H
  have A := projectedLoss hs' P U hq hr root
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  change c - h s / (s:ℝ) * c - (h s / (s:ℝ) + e s / (s:ℝ)) * log r ≤ log (t s) / s
  rw [le_div_iff₀ sp, sub_mul, sub_mul, ← add_div, mul_right_comm (_ / _) (log r),
    div_mul_cancel₀ _ sp.ne', mul_right_comm (_ / _) c, div_mul_cancel₀ _ sp.ne']
  unfold c
  linarith

end OverlapRate
#print axioms OverlapRate.projectedLoss
#print axioms OverlapRate.projected
