import CollectiveRate
import ReadStates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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

namespace CollectiveDepth
open Matrix
section
variable {n k : ℕ} {F R : Type} [Fintype F] [Fintype R]
  [Nonempty F] [Nonempty R] [DecidableEq F] [DecidableEq R]
  (e : (F × R) ≃ (AllWires.box n).pos) (U : AgeChannel.Box F R)

def port (D : Matrix F F ℂ) (X : Table n) : Table n :=
  (deliver D U (X.submatrix e e)).submatrix e.symm e.symm

/- Both infinite pasts and the entire common suffix use the very same
   tensor decomposition and unitary. Only the fresh densities vary. -/
theorem fixedPort (unit : Uᴴ * U = 1) (card : Fintype.card F = 2^k)
    {q ε : ℝ} {T : ℕ} (A B C : ℕ → Matrix F F ℂ)
    (a : ∀ i, density (A i)) (b : ∀ i, density (B i)) (c : ∀ i < T, density (C i))
    (X Y : ℕ → Table n) (x : ∀ i, density (X i)) (y : ∀ i, density (Y i))
    (pastX : ∀ i, X i = noise n q (port e U (A i) (X (i+1))))
    (pastY : ∀ i, Y i = noise n q (port e U (B i) (Y (i+1))))
    (test : ε < amt
      (SignalEcho.half (trajectory n q (fun i => port e U (C i)) (X 0) T) -
       SignalEcho.half (trajectory n q (fun i => port e U (C i)) (Y 0) T))) :
    witness q ε k T := by
  have ok (D : Matrix F F ℂ) (d : density D) : admitted k (port e U D) :=
    (ReadStates.morning e d U unit card le_rfl).1
  have history (Z : ℕ → Table n) (z : ∀ i, density (Z i))
      (D : ℕ → Matrix F F ℂ) (d : ∀ i, density (D i))
      (past : ∀ i, Z i = noise n q (port e U (D i) (Z (i+1)))) :
      SignalEcho.History n q (k * log 2) Z := by
    refine ⟨z, fun i => ⟨port e U (D i), (ok _ (d i)).1, ?_⟩⟩
    rw [(SignalStates.scales (ok _ (d i)).1 _).1, past i]
    exact ((WashProduct.laws (actual n)).2 q |>.scale _ _).symm
  exact ⟨n, fun i => port e U (C i), X, Y, fun i hi => ok _ (c i hi),
    history X x A a pastX, history Y y B b pastY, test⟩
end
end CollectiveDepth
#print axioms CollectiveDepth.fixedPort

/- Equation (5) only promises an eventual logarithmic correction.
   No bound on the required working width enters this implication. -/
theorem CollectiveDepth.ofEstimate {q ε : ℝ} (lo : 0 < q) (hi : q < 1)
    (ep : 0 < ε) (small : ε < 1) (W : ℕ → ℕ) (κ : ℕ → ℝ) (C : ℝ)
    (realized : ∀ k T, W k = T+1 → CollectiveDepth.witness q ε k T)
    (correction : ∀ᶠ k : ℕ in atTop, |κ k - k * log 2| ≤ C * log k)
    (collective : ∀ᶠ k in atTop, (1-ε) * exp (κ k * ∑' j, AgeSeries.term (q^2) j)
      ≤ (W k : ℝ) + 1) :
    Tendsto (CollectiveRate.rate W) atTop (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply CollectiveDepth.exactRate lo hi ep small W κ realized _ collective
  have l : Tendsto (fun k : ℕ => log k / (k:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have z := l.const_mul C
  rw [mul_zero] at z
  have both : ∀ᶠ k : ℕ in atTop, log 2 - C * (log k / k) ≤ κ k / k ∧
      κ k / k ≤ log 2 + C * (log k / k) := by
    filter_upwards [correction, eventually_gt_atTop 0] with k bound hk
    have pos : (0:ℝ) < k := by positivity
    obtain ⟨a,b⟩ := abs_le.mp bound
    constructor <;> field_simp <;> linarith
  have low := (tendsto_const_nhds (x := log 2)).sub z
  have high := (tendsto_const_nhds (x := log 2)).add z
  rw [sub_zero] at low
  rw [add_zero] at high
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
#print axioms CollectiveDepth.ofEstimate
