import SignedWash
import PortMoment

/- Normalize every quantity by the same number of rows. The signal
   may be signed. No negative power is taken on its zero entries. -/
noncomputable section
open Matrix ShiftedGain WireGauge WireNoise AxesGain CornerAxes BlockEnergy TwoCopies
open scoped MatrixOrder ComplexOrder
namespace SignalSize
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def avg (X : Mat) := pair 1 X / Fintype.card n
def sqr (X : Mat) := pair X X / Fintype.card n
def amt (X : Mat) := gauge X 1

lemma scalar (U : unitary Mat) {X Y : Mat} {x y : n → ℝ}
    (a : axes U X = diagR x) (b : axes U Y = diagR y) :
    pair X Y = ∑ i, x i * y i := by
  rw [← preserve U, a, b, pair, adj, diagR, diagR, diagonal_mul_diagonal,
    trace_diagonal, Complex.re_sum]
  simp

lemma average (U : unitary Mat) {X : Mat} {x : n → ℝ} (a : axes U X = diagR x) :
    avg X = (∑ i, x i) / Fintype.card n := by
  have b : axes U 1 = diagR (fun _ => 1) := by simp [diagR]
  simp only [avg, scalar U b a, one_mul]

lemma absolute (U : unitary Mat) {X : Mat} {x : n → ℝ}
    (h : X.IsHermitian) (a : axes U X = diagR x) :
    amt X = (∑ i, |x i|) / Fintype.card n := by
  rw [amt, WireGauge.gauge, ← trace_axes U, TraceTotal.rotate h _ a,
      diagR, trace_diagonal, Complex.re_sum]
  simp

lemma mass {X : Mat} (h : X.PosSemidef) : amt X = avg X := by
  rw [absolute _ h.isHermitian (axesOf h.isHermitian), average _ (axesOf h.isHermitian)]
  simp only [abs_of_nonneg (h.eigenvalues_nonneg _)]

lemma energy (U : unitary Mat) {X : Mat} {x : n → ℝ} (a : axes U X = diagR x) :
    sqr X = (∑ i, x i ^ 2) / Fintype.card n := by
  simp only [sqr, scalar U a a, sq]

omit [DecidableEq n] in
lemma sqr_scale (r : ℝ) (X : Mat) : sqr (r • X) = r^2 * sqr X := by
  rw [sqr, sqr, BlockEnergy.scale, swap, BlockEnergy.scale]
  ring

theorem first (k : ℕ) {X : Table k} (h : X.IsHermitian) (s : amt X ≤ 1)
    {q : ℝ} (a : 0 < q) (b : q < 1) (alive : 0 < sqr (noise k q X)) :
    Real.log (sqr (noise k q X)) ≤ ReservoirLimit.theta q * Real.log (sqr X) := by
  let x := fun i => |h.eigenvalues i|
  have mass1 : PortMoment.moment x 1 ≤ 1 := by
    rw [absolute _ h (axesOf h)] at s
    simpa only [PortMoment.moment, Real.rpow_one] using s
  have mass2 : PortMoment.moment x 2 = sqr X := by
    rw [energy _ (axesOf h)]
    simp only [PortMoment.moment, x, Real.rpow_two, sq_abs]
  let Y := noise k q X
  have hy : Y.IsHermitian := by
    obtain ⟨A,B,p,r,e,_⟩ := SignedWash.parts h
    have l := (WashProduct.laws (actual k)).2 q
    have neg := l.scale (-1) B
    have z : Y = noise k q A - noise k q B := by
      unfold Y
      rw [e, sub_eq_add_neg, l.sum]
      simpa [sub_eq_add_neg] using congrArg (fun Z => noise k q A + Z) neg
    rw [z]
    exact (WashLimits.positive (actual k) p a.le b.le).isHermitian.sub
      (WashLimits.positive (actual k) r a.le b.le).isHermitian
  have f := SignedWash.forward k h a b.le
  rw [WireGauge.two hy, WireGauge.read h] at f
  have t := PortMoment.forward x (fun _ => abs_nonneg _) mass1 a b
    (Real.sqrt_pos.mpr alive) f
  rw [mass2, Real.log_sqrt alive.le] at t
  linarith only [t]

end SignalSize
#print axioms SignalSize.scalar
#print axioms SignalSize.absolute
#print axioms SignalSize.energy
#print axioms SignalSize.first
