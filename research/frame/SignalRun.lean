import SignalStep

/- The input to each layer is the post-delivery signal. Permit a
   different delivery at every tick. Its two obligations are trace
   contraction and the stated bound on the squared size. -/
noncomputable section
open Matrix Real ShiftedGain SignalSize WireNoise ReservoirLimit SignalStep
open scoped MatrixOrder ComplexOrder
namespace SignalRun

theorem contract (k : ℕ) {X : Table k} (x : X.IsHermitian) (tr : avg X = 0)
    {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1) : amt (noise k q X) ≤ amt X := by
  obtain ⟨H,C,e,_,p,_,_,t⟩ := SignalLoss.loss (actual k) a b x tr
  have g := SignedWash.nonnegative (SignalTest.positive e) (WashLimits.positive (actual k) p a b)
  linarith only [(div_nonneg g (by positivity : 0 ≤ (Fintype.card (AllWires.box k).pos : ℝ))).trans t]

theorem live (k : ℕ) {X : Table k} (a : 0 < amt X) : 0 < sqr X := by
  have h : X ≠ 0 := by
    intro h
    rw [h, SignalSize.mass (Matrix.PosSemidef.zero)] at a
    simp [avg, pair] at a
  exact div_pos (self_pos h) (by positivity)

structure Run (k T : ℕ) (q : ℝ) (X Y : ℕ → Table k) (supply : ℕ → ℝ) : Prop where
  start : amt (X 0) ≤ 1
  signed : ∀ i < T, (Y i).IsHermitian
  balance : ∀ i < T, avg (Y i) = 0
  delivery : ∀ i < T, amt (Y i) ≤ amt (X i)
  power : ∀ i < T, sqr (Y i) ≤ sqr (X i) * exp (supply i - supply (i+1))
  output : ∀ i < T, X (i+1) = noise k q (Y i)

theorem bound (k : ℕ) {T : ℕ} (t : 0 < T) {q p ε : ℝ}
    (lo : 0 < q) (hi : q < 1) (pos : 0 < p) (cap : p < 1-q^2) (ep : 0 < ε)
    (X Y : ℕ → Table k) (supply : ℕ → ℝ) (run : Run k T q X Y supply)
    (finish : ε < amt (X T)) :
    let B := (1-other q p)/other q p
    T * log (charge ε p B * T) ≤ rate q p *
      ((supply 0 - supply T) + log (sqr (X 0)) - log (sqr (X T))) := by
  let B := (1-other q p)/other q p
  obtain ⟨ht,_,r,s,_,f⟩ := admissible lo hi pos cap
  have bp : 0 < B := div_pos (sub_pos.mpr s) r
  have lower (i) (h : i < T) : amt (X (i+1)) ≤ amt (Y i) := by
    rw [run.output i h]
    exact contract k (run.signed i h) (run.balance i h) lo.le hi.le
  have order (i j : ℕ) (a : i ≤ j) (b : j ≤ T) : amt (X j) ≤ amt (X i) := by
    induction j, a using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have l : j < T := b
      exact (lower j l).trans ((run.delivery j l).trans (ih l.le))
  let h (i : ℕ) := log (sqr (X i))
  have step (i) (l : i < T) :
      h (i+1) ≤ theta q * (h i + (supply i - supply (i+1))) ∧
      charge ε p B * exp (-B * (h i + (supply i - supply (i+1)))) ≤
        amt (X i) - amt (X (i+1)) := by
    have liveOut := finish.trans_le (order (i+1) T l le_rfl)
    have low := liveOut.trans_le (lower i l)
    have m := (run.delivery i l).trans ((order 0 i (Nat.zero_le _) l.le).trans run.start)
    have y : sqr (Y i) ≤ exp (h i + (supply i - supply (i+1))) := by
      have liveIn := live k (ep.trans (low.trans_le (run.delivery i l)))
      rw [exp_add, show h i = log (sqr (X i)) from rfl, exp_log liveIn]
      exact run.power i l
    have w := live k (ep.trans liveOut)
    rw [run.output i l] at w
    have e := SignalStep.both k (run.signed i l) (run.balance i l) ep low.le m y w lo hi pos cap
    rw [← run.output i l] at e
    exact ⟨e.1, e.2.trans (sub_le_sub (run.delivery i l) le_rfl)⟩
  rw [f]
  exact ceiling t (fun i => amt (X i)) h supply (A := charge ε p B)
    (by unfold SignalStep.charge; positivity) bp.le ht run.start (ep.trans finish).le
    (fun i l => (step i l).1) (fun i l => (step i l).2)

end SignalRun
#print axioms SignalRun.contract
#print axioms SignalRun.live
#print axioms SignalRun.bound
