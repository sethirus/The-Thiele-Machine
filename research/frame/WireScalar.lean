import BlockStep
import WireBend

/- Undo the normalization of the two eigenvalues, including a
   vanishing eigenvalue or a completely blank table. -/
noncomputable section
open ContinuousGain
namespace WireScalar

lemma scale {d : ℝ} (hd : 0 < d) (z : ℝ) :
    term (d*z) = d * term z + z * term d := by
  by_cases hz : z = 0
  · simp [hz, term]
  rw [term, term, term, Real.log_mul hd.ne' hz]
  ring

lemma ordered {x y : ℝ} (hy : 0 ≤ y) (le : y ≤ x) (hx : 0 < x) :
    (BlockGain.g x + BlockGain.g y)/2 - term ((x^2+y^2)/2) ≤
    2 * ((x^2+y^2)/2 - ((x+y)/2)^2) := by
  let d := (x^2+y^2)/2
  let h := (x^2-y^2)/(2*d)
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 ≤ h := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy le _)) (by positivity)
  have ht : h ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
    unfold d
    nlinarith
  have l : d*(1+h) = x^2 := by unfold h; field_simp; unfold d; ring
  have r : d*(1-h) = y^2 := by unfold h; field_simp; unfold d; ring
  have k : d * Real.sqrt (1-h^2) = x*y := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by nlinarith), mul_pow, ← l, ← r]
    ring
  have z : d * ((term (1+h) + term (1-h))/2) ≤ d * (1 - Real.sqrt (1-h^2)) :=
    mul_le_mul_of_nonneg_left (WireBend.binary hn ht) hd.le
  have a := scale hd (1+h)
  have b := scale hd (1-h)
  rw [l] at a
  rw [r] at b
  change (term (x^2) + term (y^2))/2 - term d ≤ 2 * (d - ((x+y)/2)^2)
  rw [a,b]
  have de : 2*d = x^2 + y^2 := by unfold d; ring
  linarith only [k,z,de]

theorem two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (BlockGain.g x + BlockGain.g y)/2 - term ((x^2+y^2)/2) ≤
    2 * ((x^2+y^2)/2 - ((x+y)/2)^2) := by
  rcases le_total y x with h|h
  · rcases hx.eq_or_lt with e|p
    · have z := hy.antisymm (h.trans e.ge)
      subst x y
      simp [BlockGain.g, term]
    exact ordered hy h p
  · rw [add_comm (BlockGain.g x), add_comm (x^2), add_comm x y]
    rcases hy.eq_or_lt with e|p
    · have z := hx.antisymm (h.trans e.ge)
      subst y x
      simp [BlockGain.g, term]
    exact ordered hx h p
end WireScalar
#print axioms WireScalar.scale
#print axioms WireScalar.ordered
#print axioms WireScalar.two
