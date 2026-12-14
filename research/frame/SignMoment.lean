import SignSlope

/- The two signs have mean one even if most of the eigenvalues
   vanish. Use their own positive entries as the averaging weights. -/
noncomputable section
open Matrix Real Finset WireGauge SignCancel SignalSize ReadPower SignalTest AxesGain CornerAxes
open scoped MatrixOrder ComplexOrder
namespace SignMoment
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] in
theorem jensen (x : n → ℝ) (h : ∀ i, 0 ≤ x i) (m : (∑ i, x i) / Fintype.card n = 1)
    {r : ℝ} (hr : 0 < r) :
    exp ((r-1)*((∑ i, x i * log (x i)) / Fintype.card n)) ≤ (∑ i, x i^r) / Fintype.card n := by
  let w (i : n) := x i / Fintype.card n
  let p (i : n) := (r-1)*log (x i)
  have z (i : n) : w i * exp (p i) = (x i)^r / Fintype.card n := by
    unfold w p
    rcases (h i).eq_or_lt with l|l
    · rw [← l,zero_rpow hr.ne'];simp
    rw [div_mul_eq_mul_div, mul_comm (r-1), ← rpow_def_of_pos l, rpow_sub_one l.ne']
    field_simp
  have e (i : n) : w i * p i = (r-1)*(x i*log (x i)/Fintype.card n) := by
    unfold w p;ring
  have t := convexOn_exp.map_sum_le (t := univ) (w := w) (p := p)
    (fun i _ => div_nonneg (h i) (by positivity)) (by unfold w;rw [← sum_div,m])
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,e,z,← mul_sum,← sum_div] using t

theorem lower {X : Mat} (x : X.PosSemidef) (m : avg X = 1) {r : ℝ} (hr : 0 < r) :
    exp (-((1-r)/r)*deficit X) ≤ gauge X r := by
  have e := axesOf x.isHermitian
  rw [average _ e] at m
  have a := jensen _ x.eigenvalues_nonneg m hr
  have b := rpow_le_rpow (exp_pos _).le a (show 0 ≤ 1/r by positivity)
  rw [← spectral x,← exp_mul] at b
  rw [show -((1-r)/r)*deficit X = (r-1)*deficit X*(1/r) by ring,
    deficit, SignDiagonal.table x.isHermitian e]
  exact b

omit [Nonempty n] in
theorem test {H : Mat} (e : Effect H) (half : 1/2 ≤ avg H)
    {p : ℝ} (hp : 0 < p) (sp : p < 1) :
    (1/2:ℝ)^(1/p) ≤ gauge H p := by
  have ph := SignalTest.positive e
  obtain ⟨U,x,a,lo,hi⟩ := e
  have f : gauge H p = PortMoment.size x p := by
    rw [WireGauge.gauge, ← trace_axes U, TraceTotal.rotate ph.isHermitian _ a,
      diagR, trace_diagonal, Complex.re_sum]
    simp only [Function.comp_apply, Complex.ofReal_re, abs_of_nonneg (lo _)]
    rfl
  rw [f]
  rw [average U a] at half
  exact PortMoment.effect x lo hi (by simpa [PortMoment.moment] using half) hp sp

end SignMoment
#print axioms SignMoment.jensen
#print axioms SignMoment.lower
#print axioms SignMoment.test
