import WireBounds
import Mathlib.Analysis.MeanInequalitiesPow

/- If the noise is stronger than the equality case we may start the
   reverse dial higher and still arrive at exactly the same power. -/
noncomputable section
open Real Finset TwoDials
namespace PowerOrder
variable {n : Type} [Fintype n] [Nonempty n]

theorem ordered {x : n → ℝ} (h : ∀ i, 0 ≤ x i) {p u : ℝ} (hp : 0 < p) (le : p ≤ u) :
    mean x p ≤ mean x u := by
  have hu := hp.trans_le le
  have c : (0 : ℝ) < Fintype.card n := by positivity
  let w : n → ℝ := fun _ => (Fintype.card n : ℝ)⁻¹
  have s : ∑ i, w i = 1 := by simp [w, c.ne']
  have e := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun i => x i ^ p)
    (fun _ _ => (inv_pos.mpr c).le) s (fun i _ => rpow_nonneg (h i) _)
    (show 1 ≤ u/p by rwa [le_div_iff₀ hp, one_mul])
  have t (i : n) : (x i ^ p) ^ (u/p) = x i ^ u := by
    rw [← rpow_mul (h i), mul_div_cancel₀ _ hp.ne']
  simp only [t, w, ← div_eq_inv_mul, ← Finset.sum_div] at e
  have pp : 0 ≤ (∑ i, x i ^ p) / Fintype.card n :=
    div_nonneg (sum_nonneg fun i _ => rpow_nonneg (h i) _) c.le
  have k := Real.rpow_le_rpow (rpow_nonneg pp _) e (one_div_pos.mpr hu).le
  rw [← rpow_mul pp, show u/p * (1/u) = 1/p by field_simp] at k
  exact k

theorem adjust {q p r : ℝ} (a : 0 < q) (hp : 0 < p)
    (hr : 0 < r) (sr : r < 1) (b : q^2 ≤ (1-p)*(1-r)) :
    q ≤ 1 ∧ ∃ u : ℝ, p ≤ u ∧ u < 1 ∧ 1-(1-u)/q^2 = -r/(1-r) := by
  have d := sub_pos.mpr sr
  have e : (1-p)*(1-r) ≤ 1 := by nlinarith
  refine ⟨by nlinarith, 1-q^2/(1-r), ?_, ?_, ?_⟩
  · rw [le_sub_comm, div_le_iff₀ d]
    exact b
  · exact sub_lt_self _ (by positivity)
  · field_simp
    ring

end PowerOrder
#print axioms PowerOrder.ordered
#print axioms PowerOrder.adjust
