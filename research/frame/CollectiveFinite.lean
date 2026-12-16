import CollectiveScale
import CollectiveDepth

/- A finite alternative to the external asymptotic lower premise.
   The remaining construction must supply actual traces with the
   stated rank gain and a readout at the depth being bounded. -/
noncomputable section
open Real Filter Finset CollectiveRate CollectiveScale CollectiveReadout
open scoped Topology
namespace CollectiveFinite

def supply (q ε : ℝ) (W N : ℕ → ℕ) :=
  ∀ (m : ℕ) (B : ℝ), 0 < B →
    ∃ G : ℕ → ℝ, Tendsto (fun k : ℕ => G k / k) atTop (𝓝 (2*log 2)) ∧
      ∀ᶠ k in atTop, ∃ zero one : Trace (N k) (W k) m q (cap B k) (G k),
        (1-error one) - error zero ≤ ε

variable {q ε : ℝ} {W N : ℕ → ℕ}

theorem lower (a : 0 < q) (b : q < 1) (small : ε < 1)
    (width : ∀ᶠ k in atTop, k^2 ≤ N k) (traces : supply q ε W N)
    (c : ℝ) (hc : c < ∑' j, AgeSeries.term (q^2) j) :
    ∀ᶠ k in atTop, c < rate W k := by
  obtain ⟨d,cd,dl⟩ := exists_between hc
  have series := AgeSeries.summable (by positivity : 0 < q^2) (by nlinarith)
  obtain ⟨m,dm⟩ := (series.hasSum.tendsto_sum_nat.eventually_const_lt dl).exists
  obtain ⟨L,l,low⟩ : ∃ L : ℝ, 0 < L ∧ ∀ i < m, L ≤ price (q^2) i := by
    clear dm
    induction m with
    | zero => exact ⟨1,one_pos,by simp⟩
    | succ j ih =>
      obtain ⟨v,hv,hj⟩ := ih
      refine ⟨min v (price (q^2) j),lt_min hv (CollectiveTilt.pos a b j),?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (hj i lt)
  let B := √((|log 2*d|+1)/L)
  have hb : 0 < B := by unfold B; positivity
  have high : log 2*d < L*B^2 := by
    unfold B
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ l.ne']
    linarith [le_abs_self (log 2*d)]
  obtain ⟨G,scale,run⟩ := traces m B hb
  have vanish := decay a b hb l width m scale dm high
  let K := 2*((m:ℝ)+1)
  have pk : 0 < K := by unfold K; positivity
  have below : 1 - (1-ε)/K < 1 := by linarith [div_pos (sub_pos.mpr small) pk]
  have normal : Tendsto (fun k : ℕ => (k*log 2)/(k:ℝ)) atTop (𝓝 (log 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k h
    exact (mul_div_cancel_left₀ _ (show (k:ℝ) ≠ 0 by positivity)).symm
  apply above (W := W) (κ := fun k => k*log 2) below normal _ cd
  filter_upwards [run,vanish,width,eventually_gt_atTop 0] with k r v w kp
  obtain ⟨zero,one,close⟩ := r
  obtain ⟨g,t,bd⟩ := v
  have pos : 0 < N k := lt_of_lt_of_le (by positivity) w
  have h := distinguish a b pos (show 0 ≤ cap B k by unfold cap; positivity)
    g low t zero one close
  have h' := h.trans (mul_le_mul_of_nonneg_left bd (by positivity))
  rw [sub_sub_cancel,div_mul_eq_mul_div,div_le_iff₀ pk]
  rw [exp_neg] at h'
  have e := mul_le_mul_of_nonneg_right h' (exp_pos (k*log 2*d)).le
  apply e.trans
  unfold K
  rw [← mul_assoc, mul_assoc _ (exp _ )⁻¹, inv_mul_cancel₀ (exp_pos _).ne']
  exact le_of_eq (by ring)

theorem rateOfTraces (a : 0 < q) (b : q < 1) (ep : 0 < ε) (small : ε < 1)
    (width : ∀ᶠ k in atTop, k^2 ≤ N k) (traces : supply q ε W N)
    (realized : ∀ k T, W k = T+1 → CollectiveDepth.witness q ε k T) :
    Tendsto (rate W) atTop (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply tendsto_order.2
  refine ⟨lower a b small width traces, ?_⟩
  intro c hc
  obtain ⟨d,hd,dc⟩ := exists_between hc
  filter_upwards [CollectiveDepth.ceiling a b ep W realized d hd] with k le
  exact le.trans_lt dc

end CollectiveFinite
#print axioms CollectiveFinite.lower
#print axioms CollectiveFinite.rateOfTraces

open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveFinite.rateOfTraces).run env).run {}
  for dependency in [``CollectiveSign.sign,
      ``CollectiveWash.moment,
      ``CollectiveTilt.tilt,
      ``CollectiveWindow.crossing,
      ``CollectiveReadout.distinguish,
      ``CollectiveScale.decay,
      ``CollectiveRate.unrollFinite,
      ``ReadStates.uniform,
      ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
