import SignalEcho

/- Replace both endpoint concentrations by bounds independent of the
   dimension. Only the earlier deliveries need the common cap c. -/
noncomputable section
open Matrix Real Finset SignalSize SignalEcho SignalChain SignalDelivery WireNoise
  PortHistory ReservoirLimit WireGauge
open scoped MatrixOrder ComplexOrder
namespace SignalWindow

theorem last {k : ℕ} {X : Table k} (h : X.IsHermitian)
    {ε : ℝ} (pos : 0 < ε) (alive : ε < amt X) :
    2 * log ε ≤ log (sqr X) := by
  have a : amt X ^ 2 ≤ sqr X := by
    rw [absolute _ h (axesOf h),energy _ (axesOf h), div_pow]
    have n : (0:ℝ) < Fintype.card (AllWires.box k).pos := by positivity
    have s : (∑ i, |h.eigenvalues i|)^2 ≤
        (Fintype.card (AllWires.box k).pos : ℝ) * ∑ i, |h.eigenvalues i|^2 := by
      rw [← card_univ]
      exact sq_sum_le_card_mul_sum_sq
    simp only [sq_abs] at s
    rw [div_le_iff₀ (by positivity),sq (Fintype.card _ : ℝ),← mul_assoc,div_mul_cancel₀ _ n.ne']
    exact s.trans_eq (mul_comm _ _)
  have t := log_le_log (pow_pos pos 2) ((pow_le_pow_left₀ pos.le alive.le 2).trans a)
  simpa only [log_pow,Nat.cast_ofNat] using t

theorem cap {k : ℕ} {q c : ℝ} (lo : 0 < q) (hi : q < 1) (cost : 0 ≤ c)
    {X Y : ℕ → Table k} (x : History k q c X) (y : History k q c Y) :
    log (sqr (SignalEcho.half (X 0) - SignalEcho.half (Y 0))) ≤ budget (theta q) c := by
  have a : 0 ≤ theta q := by unfold theta; positivity
  have b : theta q < 1 := by
    unfold theta
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [SignalEcho.size]
  by_cases w : 0 < weight (X 0 - Y 0)
  · exact initial a b X Y x.state y.state (smooth lo hi x) (smooth lo hi y) w
  · have z : weight (X 0 - Y 0) = 0 := le_antisymm (le_of_not_gt w)
      (mul_nonneg (by positivity) (PortPower.positive _))
    rw [z,zero_div,log_zero]
    exact div_nonneg (mul_nonneg a cost) (sub_nonneg.mpr b.le)

theorem ceiling {k T : ℕ} (t : 0 < T) {q p c ε : ℝ}
    (lo : 0 < q) (hi : q < 1) (pos : 0 < p) (u : p < 1-q^2)
    (cost : 0 ≤ c) (ep : 0 < ε)
    {X Y : ℕ → Table k} (x : History k q c X) (y : History k q c Y)
    (D : ℕ → Table k → Table k) (s : ℕ → ℝ)
    (d : ∀ i < T, Delivery (D i) (s i - s (i+1)))
    (finish : ε < amt (trajectory k q D (SignalEcho.half (X 0) - SignalEcho.half (Y 0)) T)) :
    let r := other q p
    let b := (1-r)/r
    T * log (SignalStep.charge ε p b * T) ≤ rate q p *
      ((s 0 - s T) + budget (theta q) c - 2 * log ε) := by
  obtain ⟨a,m⟩ := SignalEcho.start (x.state 0)
  obtain ⟨b,l⟩ := SignalEcho.start (y.state 0)
  obtain ⟨h,tr,w⟩ := SignalDelivery.start a b m l
  have live := last (SignalChain.make k lo hi D s d h tr w).1 ep finish
  have init := cap lo hi cost x y
  obtain ⟨ht,_,r,o,_,e⟩ := admissible lo hi pos u
  have positive : 0 ≤ rate q p := by
    rw [e]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr o.le) r.le) (sub_nonneg.mpr ht.le)
  exact (SignalChain.ceiling k t lo hi pos u ep D s d a b m l finish).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add_right init _) live) positive)

end SignalWindow
#print axioms SignalWindow.last
#print axioms SignalWindow.cap
#print axioms SignalWindow.ceiling
