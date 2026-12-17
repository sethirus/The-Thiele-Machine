import Lean.Util.CollectAxioms
import CollectiveOptimum

/- Five fresh wires, retention nine tenths, tolerance one hundredth.
   The estimate includes the starting cost in each sixteen-step block. -/
noncomputable section
open Real Finset WireNoise SignalChain SignalSize SignalDelivery PortHistory
  ReservoirLimit ReadAllowance ReadPair ReadBlock ReadStretch ReadWindow ReadDepth
namespace FiveWires
variable {n T : ℕ} {P : ℕ → Table n → Table n} {X : Table n}

theorem tolerance : -(20/3) * log 2 ≤ log ((1:ℝ)/100) := by
  have e := log_le_log (by positivity : 0 < ((2:ℝ)^20)⁻¹)
    (by norm_num : ((2:ℝ)^20)⁻¹ ≤ ((1:ℝ)/100)^3)
  rw [log_inv, log_pow, log_pow] at e
  push_cast at e
  linarith

set_option maxHeartbeats 1600000 in
theorem limit (d : ∀ i < T, admitted 5 (P i))
    (x : ready X (budget (theta (9/10)) (5 * log 2)))
    (live : 1/100 ≤ amt (trajectory n (9/10) P X T)) : T < 2^95 := by
  by_contra! h
  have lo : (0:ℝ) < 9/10 := by norm_num
  have hi : (9:ℝ)/10 < 1 := by norm_num
  have hp : (0:ℝ) < 1/18 := by norm_num
  have cap : (1:ℝ)/18 < 1-(9/10)^2 := by norm_num
  have g := ReadWindow.total (q := 9/10) (p := 1/18) (ε := 1/100) (t := 15)
    lo hi hp cap (by norm_num)
    (fun i l => (d i l).1) x live (c := full (9/10) (1/18) 5) (by
      intro i l s A ha
      have u := rangePower lo hi hp cap s
      exact (d i l).2 _ u.1 u.2.1 ha)
    (J := 2^91) (by positivity) (by norm_num at h ⊢; exact h)
  simp only [ReadDepth.sum lo hi hp cap,sum_const,card_range,nsmul_eq_mul] at g
  have b := le_of_mul_le_mul_left g (by positivity)
  rw [ReadBlock.charge, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by positivity),log_rpow (by norm_num)] at b
  simp only [boundary,log_div (by norm_num : (1:ℝ)/100 ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    BlockRate.slope,ReadDepth.old,theta,sum_range_succ,sum_range_zero] at b
  norm_num [BlockRate.weight] at b
  linarith [tolerance,log_pos (by norm_num : (1:ℝ) < 2)]

theorem histories (h : CollectiveDepth.witness (9/10) (1/100) 5 T) : T < 2^95 := by
  obtain ⟨n,P,X,Y,d,x,y,live⟩ := h
  let q : ℝ := 9/10
  have init := initial (by unfold q; norm_num : 0 < q) (by unfold q; norm_num : q < 1)
    (by positivity : 0 ≤ ((5:ℕ):ℝ) * log 2) x y
  have step := fun i l => (d i l).1
  let Z := SignalEcho.half (X 0) - SignalEcho.half (Y 0)
  have eq (i : ℕ) (l : i ≤ T) :
      trajectory n q P Z i = SignalEcho.half (trajectory n q P (X 0) i) -
        SignalEcho.half (trajectory n q P (Y 0) i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have law := (WashProduct.laws (actual n)).2 q
      rw [trajectory, ih (by omega), (step i l).sub, (SignalStates.scales (step i l) _).2,
        (SignalStates.scales (step i l) _).2, trajectory, trajectory, sub_eq_add_neg, law.sum]
      have neg (A : Table n) : noise n q (-A) = -noise n q A := by
        simpa using law.scale (-1) A
      simp only [neg,SignalEcho.half,SignalEcho.scale,law.scale,sub_eq_add_neg]
  apply limit d init
  rw [eq T le_rfl]
  exact live.le

open CollectiveOptimum in
theorem device {m : ℕ} (M : Machine 5 m) : depth M (9/10) (1/100) ≤ 2^95 := by
  apply (least (by norm_num) (by norm_num) (by norm_num) M).2
  intro h
  exact (lt_irrefl _) (histories (actualPair h))

end FiveWires
#print axioms FiveWires.tolerance
#print axioms FiveWires.limit
#print axioms FiveWires.histories
#print axioms FiveWires.device

-- The finite comparison must reach the two-budget inequality from
-- the physical device, including the conversion from two histories.
open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``FiveWires.device).run env).run {}
  for dep in [``CollectiveOptimum.actualPair, ``CollectiveOptimum.least,
      ``FiveWires.histories, ``FiveWires.limit, ``ReadWindow.total,
      ``BackwardsRead.blocks, ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dep do
      throwError "missing application of {dep}"
