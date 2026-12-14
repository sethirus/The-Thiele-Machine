import SignDiagonal

/- Diagonalize the difference. After scaling to unit mean, the surviving
   sign can be more concentrated even in the weighted comparison. -/
noncomputable section
open Matrix Real Finset AxesGain CornerAxes SignDiagonal WireGauge
open scoped MatrixOrder ComplexOrder
namespace SignCancel
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix n n ℂ

def deficit (X : Mat) := raw X / Fintype.card n

theorem positive {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef)
    {U : unitary Mat} {x : n → ℝ} (diff : axes U (A-B) = diagR x)
    {t : ℝ} (hp : 0 < t) {Z : Mat} (h : Z.IsHermitian)
    (survives : axes U Z = diagR (fun i => max (x i) 0 / t))
    (unit : Z.trace.re = Fintype.card n) :
    t*deficit Z ≤ deficit A + 1/2 - t*log t := by
  let y (i : n) := max (x i) 0 / t
  let w (i : n) := (axes U A i i).re
  obtain ⟨p,e⟩ := basis a U
  have q := (basis b U).1
  have sy : ∑ i, y i = Fintype.card n := by
    rw [← trace_axes U, survives] at unit
    simpa [diagR,trace,Complex.re_sum,y] using unit
  have aux (i : n) :
      t*(y i*log (y i)) + t*log t*y i ≤ w i*log (w i) + 1/2 := by
    have cmp : x i = w i - (axes U B i i).re := by
      have m := congrArg (fun C : Mat => (C i i).re) diff
      simpa [map_sub,diagR,w] using m.symm
    have dom : t*y i ≤ w i := by
      rw [show t*y i = max (x i) 0 by unfold y; field_simp]
      exact max_le (cmp.trans_le (sub_le_self _ (Complex.nonneg_iff.mp q.diag_nonneg).1))
        (Complex.nonneg_iff.mp p.diag_nonneg).1
    have py : 0 ≤ y i := div_nonneg (le_max_right _ _) hp.le
    have s := SignedReserve.split (mul_nonneg hp.le py) dom
    rcases py.eq_or_lt with z | pos
    · simpa [← z] using s
    rw [log_mul hp.ne' pos.ne'] at s
    linarith
  have r := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sy,sum_const,card_univ,nsmul_eq_mul] at r
  have bound : ∑ i, w i * log (w i) ≤ raw A := (spread p).trans_eq e
  rw [deficit,deficit,table h survives]
  change t * ((∑ i, y i * log (y i)) / _) ≤ _
  have card : (0:ℝ) < Fintype.card n := by positivity
  field_simp
  linarith only [r,bound]

end SignCancel
#print axioms SignCancel.positive
