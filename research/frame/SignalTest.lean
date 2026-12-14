import SignalSigns

/- Read plus on the nonnegative eigenspace. This one concrete test
   attains half the normalized trace norm of a traceless signal. -/
noncomputable section
open Matrix ShiftedGain SignalSize AxesGain CornerAxes BlockEnergy TwoCopies
open scoped MatrixOrder ComplexOrder
namespace SignalTest
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def Effect (H : Mat) : Prop := ∃ (U : unitary Mat) (x : n → ℝ),
  axes U H = diagR x ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1)

lemma positive {H : Mat} (e : Effect H) : H.PosSemidef := by
  obtain ⟨U,x,a,h,_⟩ := e
  have b : H = copy U x := by rw [copy, ← a, StarAlgEquiv.symm_apply_apply]
  rw [b]
  exact (copied U x h).1

theorem choose {Y : Mat} (h : Y.IsHermitian) (tr : avg Y = 0) :
    ∃ H : Mat, Effect H ∧ Effect (1-H) ∧ pair H Y / Fintype.card n = amt Y / 2 := by
  let U := h.eigenvectorUnitary
  let y := h.eigenvalues
  let x (i : n) : ℝ := if 0 ≤ y i then 1 else 0
  have a : axes U (copy U x) = diagR x := StarAlgEquiv.apply_symm_apply _ _
  have b : axes U Y = diagR y := WireGauge.axesOf h
  have c : axes U (1-copy U x) = diagR (fun i => 1-x i) := by
    rw [map_sub, map_one, a, diagR, diagR, ← diagonal_one, diagonal_sub]
    simp
  have lo (i : n) : 0 ≤ x i := by unfold x; split <;> norm_num
  have hi (i : n) : x i ≤ 1 := by unfold x; split <;> norm_num
  refine ⟨_, ⟨U,x,a,lo,hi⟩, ⟨U,_,c,fun i => sub_nonneg.mpr (hi i),
    fun i => sub_le_self _ (lo i)⟩, ?_⟩
  have z (i : n) : x i * y i = (|y i| + y i)/2 := by
    unfold x
    split
    · next p => rw [abs_of_nonneg p]; ring
    · next p => rw [abs_of_nonpos (not_le.mp p).le]; ring
  rw [average U b] at tr
  rw [scalar U a b, absolute U h b]
  simp only [z, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [div_right_comm, add_div, tr]
  ring

theorem half [Nonempty n] (H : Mat) : 1/2 ≤ avg H ∨ 1/2 ≤ avg (1-H) := by
  have h : avg (1 : Mat) = 1 := by
    rw [avg, pair]
    simp [div_self, Fintype.card_ne_zero]
  have e : avg (1-H) = avg (1 : Mat) - avg H := by rw [avg, rightSub, sub_div]; rfl
  rw [e,h]
  rcases le_total (1/2) (avg H) with l|l
  · exact Or.inl l
  · exact Or.inr (by linarith)

theorem error {H G : Mat} (e : Effect H) (half : 1/2 ≤ avg H)
    (pos : G.PosSemidef) (one : avg G = 1) {p r z : ℝ}
    (hp : 0 < p) (sp : p < 1) (hr : 0 < r) (sr : r < 1)
    (bound : WireGauge.gauge H p * WireGauge.gauge G r ≤ z) :
    (1/2:ℝ)^(1/p) * (sqr G)^(-((1-r)/r)) ≤ z := by
  have ph := positive e
  obtain ⟨U,x,a,lo,hi⟩ := e
  have f : WireGauge.gauge H p = PortMoment.size x p := by
    rw [WireGauge.gauge, ← trace_axes U, TraceTotal.rotate ph.isHermitian _ a,
      diagR, trace_diagonal, Complex.re_sum]
    simp only [Function.comp_apply, Complex.ofReal_re, abs_of_nonneg (lo _)]
    rfl
  rw [f, WireGauge.nonnegative pos] at bound
  rw [average U a] at half
  rw [average _ (WireGauge.axesOf pos.isHermitian)] at one
  rw [SignalSize.energy _ (WireGauge.axesOf pos.isHermitian)]
  have k := PortMoment.error_floor x pos.isHermitian.eigenvalues lo hi
    (by simpa only [PortMoment.moment, Real.rpow_one] using half)
    pos.eigenvalues_nonneg (by simpa only [PortMoment.moment, Real.rpow_one] using one)
    hp sp hr sr bound
  simpa only [PortMoment.moment, Real.rpow_two] using k

end SignalTest
#print axioms SignalTest.positive
#print axioms SignalTest.choose
#print axioms SignalTest.half
#print axioms SignalTest.error
