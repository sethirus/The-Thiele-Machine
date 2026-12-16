import CollectiveRate
import ReadStates
import Lean.Util.CollectAxioms

/- A positive depth W has a witness after W-1 common letters. No
   fixed size bound is applied to these witnesses. The external input
   is explicitly separated from the upper estimate on actual states. -/
noncomputable section
open Real Filter WireNoise SignalSize SignalPort SignalChain AgeState SignalDelivery
  ReadDepth ReadStretch ReadAllowance ReadPair ReservoirLimit PortHistory
open scoped Topology
namespace CollectiveDepth

def witness (q ε : ℝ) (k T : ℕ) : Prop :=
  ∃ (n : ℕ) (P : ℕ → Table n → Table n) (X Y : ℕ → Table n),
    (∀ i < T, admitted k (P i)) ∧
    SignalEcho.History n q (k * log 2) X ∧ SignalEcho.History n q (k * log 2) Y ∧
    ε < amt (SignalEcho.half (trajectory n q P (X 0) T) -
             SignalEcho.half (trajectory n q P (Y 0) T))

theorem ceiling {q ε : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (W : ℕ → ℕ)
    (realized : ∀ k T, W k = T+1 → witness q ε k T)
    (c : ℝ) (hc : (∑' j, AgeSeries.term (q^2) j) < c) :
    ∀ᶠ k in atTop, CollectiveRate.rate W k ≤ c := by
  obtain ⟨K,U⟩ := ReadStates.uniform lo hi ep hc
  filter_upwards [eventually_ge_atTop K] with k hk
  unfold CollectiveRate.rate
  cases e : W k with
  | zero =>
    have hn : 0 ≤ ∑' j, AgeSeries.term (q^2) j := by
      apply tsum_nonneg
      intro j
      exact div_nonneg (by positivity)
        (sub_nonneg.mpr (AgeFlips.less (by positivity : 0 < q^2) (by nlinarith) j).le)
    simpa using hn.trans hc.le
  | succ T =>
    obtain ⟨n,P,X,Y,legal,x,y,test⟩ := realized k T e
    exact U k hk n T P legal X Y x y test

theorem exactRate {q ε : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (small : ε < 1)
    (W : ℕ → ℕ) (κ : ℕ → ℝ)
    (realized : ∀ k T, W k = T+1 → witness q ε k T)
    (scale : Tendsto (fun k : ℕ => κ k / k) atTop (𝓝 (log 2)))
    (collective : ∀ᶠ k in atTop, (1-ε) * exp (κ k * ∑' j, AgeSeries.term (q^2) j)
      ≤ (W k : ℝ) + 1) :
    Tendsto (CollectiveRate.rate W) atTop (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply CollectiveRate.meet small scale collective
  exact ceiling lo hi ep W realized
end CollectiveDepth
#print axioms CollectiveDepth.ceiling
#print axioms CollectiveDepth.exactRate

-- Examine the checked term. Importing a common result without using it
-- cannot pass this check.
open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveDepth.exactRate).run env).run {}
  for dependency in [``CollectiveRate.meet, ``ReadStates.uniform, ``ReadDepth.trialBound,
      ``ReadWindow.segment, ``BlockRate.counted, ``BackwardsRead.blocks,
      ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
