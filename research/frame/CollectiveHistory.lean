import CollectiveGain
import CollectiveFinite

/- One distribution for each date, counted back from reading time.
   The last d+1 marginals also come from a joint law on paths, so we can
   ask which pole wins after writing a bit and waiting d days. -/
noncomputable section
open Real Filter Finset CollectiveRank CollectiveScale CollectiveReadout
  CollectiveWash CollectiveGain CollectiveWindow
open scoped Topology
namespace CollectiveHistory

structure Record (n k d : ℕ) (q : ℝ) where
  μ : ℕ → Word n → ℝ
  prob : ∀ i x, 0 ≤ μ i x
  total : ∀ i, ∑ x, μ i x = 1
  prepare : Word n → Word n
  leading : ∀ x, 0 ≤ excess (prepare x)
  position : ∀ x, ranked n k |excess x| (excess (prepare x))
  wash : ∀ i y, μ i y = ∑ x, μ (i+1) x * law q (prepare x) y
  weight : CollectiveReadout.Path n d → ℝ
  valid : ∀ x, 0 ≤ weight x
  full : ∑ x, weight x = 1
  marginal : ∀ i : Fin (d+1), ∀ (f : ℝ → ℝ),
    ∑ x, weight x * f (excess (x i)) = expect (μ i.val) f

variable {n k d : ℕ} {q ε B : ℝ} {W N : ℕ → ℕ}

def miss (r : Record n k d q) :=
  ∑ x, r.weight x * (if wrong x then (1 : ℝ) else 0)

def trace (r : Record n k d q) (m : ℕ)
    (hb : 0 < B) (hk : 3 ≤ k) (wide : k^2 ≤ n) (tight : n ≤ k^2+1)
    (big : B+2 < √(k:ℝ)) : Trace n d m q (cap B k) (gain B k) where
  weight := r.weight
  prob := r.valid
  total := r.full
  window j := {
    μ := fun i => r.μ (j.val + i)
    prepare := fun _ => r.prepare
    prob := fun _ _ => r.prob _
    total := fun _ _ => r.total _
    leading := fun _ _ => r.leading
    gain := by
      intro i _ x cut
      simpa only [sq_abs] using square hb hk wide tight big (abs_nonneg _) (r.leading x)
        cut (r.position x)
    wash := fun _ _ => r.wash _
  }
  marginal := r.marginal

theorem exactRate (a : 0 < q) (b : q < 1) (ep : 0 < ε) (small : ε < 1)
    (width : ∀ᶠ k in atTop, k^2 ≤ N k ∧ N k ≤ k^2+1)
    (history : ∀ᶠ k in atTop, ∃ zero one : Record (N k) k (W k) q,
      (1-miss one) - miss zero ≤ ε)
    (realized : ∀ k T, W k = T+1 → CollectiveDepth.witness q ε k T) :
    Tendsto (CollectiveRate.rate W) atTop (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply CollectiveFinite.rateOfTraces a b ep small (width.mono fun _ h => h.1) _ realized
  intro m B hb
  refine ⟨gain B,scale B,?_⟩
  have large : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [width,history,eventually_ge_atTop 3,large.eventually (eventually_gt_atTop (B+2))]
    with k w h hk big
  obtain ⟨zero,one,close⟩ := h
  exact ⟨trace zero m hb hk w.1 w.2 big,trace one m hb hk w.1 w.2 big,close⟩

end CollectiveHistory
#print axioms CollectiveHistory.exactRate

open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveHistory.exactRate).run env).run {}
  for dependency in [``CollectiveLayer.mode,
      ``CollectiveLayer.entropy,
      ``CollectiveRank.tail,
      ``CollectiveGain.square,
      ``CollectiveGain.scale,
      ``CollectiveFinite.rateOfTraces,
      ``CollectiveSign.sign,
      ``CollectiveWindow.crossing,
      ``ReadStates.uniform,
      ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
