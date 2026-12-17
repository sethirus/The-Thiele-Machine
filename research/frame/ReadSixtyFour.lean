import Lean.Util.CollectAxioms
import CollectiveOptimum
import ReadBiased

/- Connect the numerical bounds to actual inputs on the fixed port.
   The extra spectral condition applies only to the common suffix. -/
noncomputable section
open Real WireNoise SignalChain SignalSize SignalDelivery PortHistory
  ReservoirLimit ReadAllowance ReadPair ReadBlock ReadStretch ReadDepth
  CollectiveDepth CollectiveOptimum ReadCoins
namespace ReadSixtyFour

variable {n m T : ℕ} {M : Machine 64 m}

theorem transfer {P : ℕ → Table n → Table n} {X Y : ℕ → Table n}
    (d : ∀ i < T, admitted 64 (P i))
    (x : SignalEcho.History n (1/2) (64 * log 2) X)
    (y : SignalEcho.History n (1/2) (64 * log 2) Y)
    (live : 1/4 < amt (SignalEcho.half (trajectory n (1/2) P (X 0) T) -
                       SignalEcho.half (trajectory n (1/2) P (Y 0) T))) :
    T < 2^45 ∧ ((∀ i < T, supplied 64 (P i)) → T < 2^26) := by
  let q : ℝ := 1/2
  have init := initial (by unfold q; norm_num : 0 < q) (by unfold q; norm_num : q < 1)
    (by positivity : 0 ≤ (64:ℝ) * log 2) x y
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
  have h : 1/4 ≤ amt (trajectory n q P Z T) := by rw [eq T le_rfl]; exact live.le
  exact ⟨ReadExample.wires d init h, fun c => ReadBiased.bound c init h⟩

theorem device (box : Machine 64 m) : depth box (1/2) (1/4) ≤ 2^45 := by
  apply (least (by norm_num) (by norm_num) (by norm_num) box).2
  intro h
  obtain ⟨n,P,X,Y,d,x,y,live⟩ := actualPair h
  exact (lt_irrefl _) (transfer d x y live).1

theorem biased (X Y : Echo M (1/2)) (same : ∀ i < T, X.letter i = Y.letter i)
    (coin : ∀ i < T, coins 64 (X.letter i))
    (live : 1/4 < amt (SignalEcho.half (X.state 0) - SignalEcho.half (Y.state 0))) :
    T < 2^26 := by
  let e := layout M.positive
  let C := fun i => X.letter (T-1-i)
  let P := fun i => port e M.U (C i)
  have hist (Z : Echo M (1/2)) :
      SignalEcho.History (64+m-1) (1/2) (64 * log 2) (fun i => Z.state (T+i)) := by
    refine ⟨fun _ => Z.valid _, fun i => ?_⟩
    have a : Delivery (port e M.U (Z.letter (T+i))) (64 * log 2) :=
      (ReadStates.morning (k := 64) (w := 64) e
      (M.valid _ (Z.allowed (T+i))) M.U M.unit (by simp [Bits]) le_rfl).1.1
    refine ⟨port e M.U (Z.letter (T+i)),a,?_⟩
    rw [(SignalStates.scales a _).1,Z.step (T+i)]
    exact ((WashProduct.laws (actual (64+m-1))).2 (1/2) |>.scale _ _).symm
  have c : ∀ i < T, supplied 64 (P i) := fun i lt =>
    ReadCoins.morning e (M.valid _ (X.allowed _)) (coin (T-1-i) (by omega)) M.U M.unit
  refine (transfer (fun i lt => (c i lt).1) (hist X) (hist Y) ?_).2 c
  simp only [P,e,Nat.add_zero]
  rw [suffix X C (T := T) (fun _ _ => rfl),
      suffix Y C (T := T) (fun i lt => same _ (by omega))]
  exact live

end ReadSixtyFour
#print axioms ReadSixtyFour.transfer
#print axioms ReadSixtyFour.device
#print axioms ReadSixtyFour.biased

open Lean in
run_cmd do
  let env ← getEnv
  for (result, deps) in [
      (``ReadSixtyFour.device,[``CollectiveOptimum.actualPair, ``ReadExample.wires]),
      (``ReadSixtyFour.biased,[``ReadCoins.morning, ``ReadBiased.bound, ``ReadExample.discounted])] do
    let (_, proof) := ((CollectAxioms.collect result).run env).run {}
    for dep in ``TwoBudgets.logarithmic :: deps do
      unless proof.visited.contains dep do
        throwError "missing application of {dep} in {result}"
