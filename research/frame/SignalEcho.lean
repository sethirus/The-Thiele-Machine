import SignalChain
import PortHistory

/- Earlier steps are indexed backwards. States have trace one, while
   the signal estimates use normalized trace on the full wire space. -/
noncomputable section
open Matrix Real SignalSize SignalDelivery SignalPort WireNoise PortHistory AgeState ReservoirLimit
open scoped MatrixOrder ComplexOrder
namespace SignalEcho
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix n n ℂ

def scale (X : Mat) := (Fintype.card n : ℝ) • X

theorem unit {X : Mat} (x : density X) :
    (scale X).PosSemidef ∧ avg (scale X) = 1 ∧ sqr (scale X) = weight X := by
  refine ⟨x.1.smul (show 0 ≤ (Fintype.card n : ℝ) by positivity), ?_, ?_⟩
  · rw [traceAvg,scale,trace_smul,x.2]
    simp [Complex.real_smul]
  · rw [scale,sqr_scale,PortHistory.convert,normalized_eq]

def half (X : Mat) := (1/2 : ℝ) • scale X

theorem start {X : Mat} (x : density X) :
    (half X).PosSemidef ∧ avg (half X) = 1/2 := by
  refine ⟨(unit x).1.smul (show (0:ℝ) ≤ 1/2 by norm_num), ?_⟩
  rw [half,traceAvg,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_div_assoc,← traceAvg,(unit x).2.1,mul_one]

omit [DecidableEq n] in
theorem size (X Y : Mat) : sqr (half X - half Y) = weight (X-Y)/4 := by
  rw [half,half,← smul_sub,scale,scale,← smul_sub,sqr_scale,sqr_scale,
      PortHistory.convert,normalized_eq]
  ring

structure History (k : ℕ) (q c : ℝ) (X : ℕ → Table k) : Prop where
  state : ∀ i, density (X i)
  earlier : ∀ i, ∃ D, Delivery D c ∧
    scale (X i) = noise k q (D (scale (X (i+1))))

theorem smooth {k : ℕ} {q c : ℝ} (lo : 0 < q) (hi : q < 1)
    {X : ℕ → Table k} (run : History k q c X) (i : ℕ) :
    log (weight (X i)) ≤ theta q * (log (weight (X (i+1))) + c) := by
  obtain ⟨D,d,h⟩ := run.earlier i
  obtain ⟨x,m,z⟩ := unit (run.state (i+1))
  have out := (unit (run.state i)).2.2
  rw [h] at out
  have a := d.pos x
  have s := SignalSize.first k a.isHermitian (by rw [mass a,d.trace,m]) lo hi
    (out.symm ▸ (bounds (run.state i)).1)
  rw [out] at s
  have cap := d.size (scale (X (i+1)))
  rw [z] at cap
  have alive : 0 < sqr (D (scale (X (i+1)))) := by
    have u := d.trace (scale (X (i+1)))
    rw [m] at u
    have t : 0 < amt (D (scale (X (i+1)))) := by rw [mass a,u]; norm_num
    exact SignalRun.live k t
  have g := log_le_log alive cap
  rw [log_mul (bounds (run.state (i+1))).1.ne' (exp_pos c).ne',log_exp] at g
  exact s.trans (mul_le_mul_of_nonneg_left g (by unfold theta; positivity))

#print axioms unit
#print axioms start
#print axioms size
#print axioms smooth
end SignalEcho
