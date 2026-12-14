import ReadDepth

/- The premises on each morning are local. Use any decomposition into
   replaced and retained wires. Their identities may change tomorrow. -/
noncomputable section
open Matrix Real WireNoise SignalSize SignalPort SignalChain AgeState SignalDelivery
  ReadDepth ReadStretch ReadAllowance ReadPair ReservoirLimit PortHistory
namespace ReadStates
variable {n k w : ℕ} {F R : Type} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]

theorem morning [Nonempty F] [Nonempty R] (e : (F × R) ≃ (AllWires.box n).pos) {D : Matrix F F ℂ} (d : density D)
    (U : AgeChannel.Box F R) (unit : Uᴴ * U = 1) (card : Fintype.card F = 2^w)
    (le : w ≤ k) :
    let P := fun X : Table n => (deliver D U (X.submatrix e e)).submatrix e.symm e.symm
    admitted k P ∧ ∀ r : ℝ, 0 < r → r < 1 → Pays P r (ReadPrice.cost D r) := by
  have a := SignalPort.reset d U unit card
  have h : (w:ℝ) * log 2 ≤ k * log 2 := mul_le_mul_of_nonneg_right
    (by exact_mod_cast le) (log_pos (by norm_num)).le
  refine ⟨⟨SignalStates.increase (SignalPort.move e a) h,?_⟩,?_⟩
  · intro r lo hi
    apply ReadAllowance.more (ReadAllowance.move e a (ReadPrice.wires d U unit lo hi card))
    exact mul_le_mul_of_nonneg_left h (div_nonneg (sub_nonneg.mpr hi.le) lo.le)
  · intro r lo hi A ha
    exact ReadAllowance.move e a (ReadPrice.price d U unit lo hi) ha

theorem uniform {q ε c : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (target : (∑' j, AgeSeries.term (q^2) j) < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (n T : ℕ) (P : ℕ → Table n → Table n),
      (∀ i < T, admitted k (P i)) → ∀ X Y : ℕ → Table n,
      SignalEcho.History n q (k * log 2) X → SignalEcho.History n q (k * log 2) Y →
      ε < amt (SignalEcho.half (trajectory n q P (X 0) T) -
                SignalEcho.half (trajectory n q P (Y 0) T)) →
      log ((T+1:ℕ):ℝ) / log 2 / k ≤ c := by
  obtain ⟨K,H⟩ := uniformBound lo hi ep target
  refine ⟨K,?_⟩
  intro k u n T P d X Y x y live
  have init := initial lo hi (by positivity : 0 ≤ (k:ℝ) * log 2) x y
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
  apply H k u n T P d Z init
  rw [eq T le_rfl]
  exact live.le

end ReadStates
#print axioms ReadStates.morning
#print axioms ReadStates.uniform
