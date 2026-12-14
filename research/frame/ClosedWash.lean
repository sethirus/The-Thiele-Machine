import TestPair
import WireGauge
import WashLimits

/- Shift each input by t times the identity and take the right limit
   at zero. Keep the same retention and powers throughout the limit. -/
noncomputable section
open Matrix WireNoise WireGauge ShiftedGain ClosedGain Topology Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ClosedWash

theorem forward (k : ℕ) {X : Table k} (h : X.PosSemidef)
    {q : ℝ} (a : 0 < q) (b : q ≤ 1) :
    size (Fintype.card (AllWires.box k).pos) (noise k q X) ≤ gauge X (1+q^2) := by
  let d : ℝ := Fintype.card (AllWires.box k).pos
  have p : 0 < 1+q^2 := by positivity
  have c : Continuous (fun t => size d (noise k q (shift X t))) :=
    (cont_size d).comp (WashLimits.layer (actual k) continuous_const (cont_shift X))
  have r := WireGauge.continuous h.isHermitian p
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      size d (noise k q (shift X t)) ≤ gauge (shift X t) (1+q^2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have x := shifted h ht
    have y := WashProduct.strict (actual k) x a b
    rw [← two y.isHermitian, agrees y (by norm_num), agrees x p.ne']
    exact WireBounds.forward k x a b
  have v := le_of_tendsto_of_tendsto
    (c.continuousWithinAt.tendsto) (r.continuousWithinAt.tendsto) e
  simpa only [shift, Complex.ofReal_zero, zero_smul, add_zero] using v

theorem pairBound (k : ℕ) {A B : Table k} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {p r q : ℝ} (hp : 0 < p) (hr : 0 < r) (sr : r < 1)
    (hq : 0 < q) (le : q^2 ≤ (1-p)*(1-r)) :
    gauge A p * gauge B r ≤
      pair A (noise k q B) / Fintype.card (AllWires.box k).pos := by
  let d : ℝ := Fintype.card (AllWires.box k).pos
  have c : Continuous (fun t => pair (shift A t) (noise k q (shift B t)) / d) :=
    (WashLimits.pairing (cont_shift A)
      (WashLimits.layer (actual k) continuous_const (cont_shift B))).div_const d
  have l := (WireGauge.continuous ha.isHermitian hp).mul
    (WireGauge.continuous hb.isHermitian hr)
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      gauge (shift A t) p * gauge (shift B t) r ≤
        pair (shift A t) (noise k q (shift B t)) / d := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have a := shifted ha ht
    have b := shifted hb ht
    rw [nonnegative a.posSemidef, nonnegative b.posSemidef]
    exact TestPair.strict k a b hp hr sr hq le
  have v := le_of_tendsto_of_tendsto
    (l.continuousWithinAt.tendsto) (c.continuousWithinAt.tendsto) e
  simpa only [Pi.mul_apply, shift, Complex.ofReal_zero, zero_smul, add_zero] using v

end ClosedWash
#print axioms ClosedWash.forward
#print axioms ClosedWash.pairBound
