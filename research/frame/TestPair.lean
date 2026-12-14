import TestAxes
import PowerOrder

/- Fix the second test's power r. For the actual retention q choose
   u so that the final power is exactly the negative partner of r.
   The room in the inequality on q gives u at least p. -/
noncomputable section
open Matrix WireNoise WireBounds PowerOrder ShiftedGain TwoDials
open scoped ComplexOrder MatrixOrder
namespace TestPair

theorem strict (k : ℕ) {A B : Table k} (a : A.PosDef) (b : B.PosDef)
    {p r q : ℝ} (hp : 0 < p) (hr : 0 < r) (sr : r < 1) (hq : 0 < q)
    (le : q^2 ≤ (1-p)*(1-r)) :
    TwoDials.mean a.isHermitian.eigenvalues p * TwoDials.mean b.isHermitian.eigenvalues r ≤
      pair A (noise k q B) / Fintype.card (AllWires.box k).pos := by
  obtain ⟨l,u,up,us,e⟩ := adjust hq hp hr sr le
  have y := WashProduct.strict (actual k) a hq l
  have step := WireBounds.reverse k a hq l us
  have s : -r/(1-r) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hr) (sub_pos.mpr sr)
  rw [e, WireBounds.mean a (hp.trans_le up).ne', WireBounds.mean y s.ne] at step
  have g := (ordered (fun i => (a.eigenvalues_pos i).le) hp up).trans step
  have pos : 0 ≤ TwoDials.mean b.isHermitian.eigenvalues r := by
    rw [← WireBounds.mean b hr.ne']
    exact (Real.exp_pos _).le
  rw [← WashProduct.symmetric (actual k)]
  exact (mul_le_mul_of_nonneg_right g pos).trans (TestAxes.pairBound y b hr sr)

end TestPair
#print axioms TestPair.strict
