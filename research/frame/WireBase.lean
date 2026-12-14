import WireScalar

/- The single-wire projection replaces both diagonal entries by the
   average. That average depends only on the trace, in every basis. -/
noncomputable section
open Matrix ShiftedGain AxesGain CrossGain CornerAxes SliceGain BlockEnergy BlockEntropy
open scoped ComplexOrder MatrixOrder
namespace WireBase
local notation "Small" => Matrix Bool Bool ℂ

lemma projection (X : Small) : bit X = X - (X.trace / 2) • (1 : Small) := by
  ext i j
  cases i <;> cases j <;> simp [bit, trace, Matrix.diag, tile, add_comm]

lemma commute (U : unitary Small) (X : Small) : axes U (bit X) = bit (axes U X) := by
  rw [projection, projection, map_sub, trace_axes, map_smul, map_one]

lemma diagonal (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H 2 (tile x y 0 0) ≤ 2 * E 2 bit (tile x y 0 0) := by
  have k := BlockEnergy.one x y 0
  have l := BlockEntropy.little x y 0
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at k l
  rw [H, TraceTotal.two, l, k]
  exact WireScalar.two hx hy

theorem positive (X : Small) (h : X.PosSemidef) : H 2 X ≤ 2 * E 2 bit X := by
  let U := h.isHermitian.eigenvectorUnitary
  let u := h.isHermitian.eigenvalues
  have k : axes U X = diagR u := by
    have z := congrArg (axes U) h.isHermitian.spectral_theorem
    unfold U axes at z ⊢
    rw [StarAlgEquiv.symm_apply_apply] at z
    exact z
  have tr := TraceTotal.read_total (U := U) (V := U) (C := X) (u := u) k
  have e : diagR u = tile (u false) (u true) 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [diagR, Matrix.diagonal, tile]
  have t : ContinuousGain.total X = ContinuousGain.total (axes U X) := by
    rw [tr, k, e, TraceTotal.two, Fintype.sum_bool, add_comm]
  have b := diagonal _ _ (h.eigenvalues_nonneg false) (h.eigenvalues_nonneg true)
  rw [H, E, t, ← preserve U X X, ← preserve U X (bit X), commute, k, e]
  exact b
end WireBase
#print axioms WireBase.commute
#print axioms WireBase.diagonal
#print axioms WireBase.positive
