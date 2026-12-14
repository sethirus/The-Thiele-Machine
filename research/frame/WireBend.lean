import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- The one-wire comparison, including a zero eigenvalue. -/
noncomputable section
open Real Set
namespace WireBend

def gap (h : ℝ) := 1 - √(1-h^2) - ((1+h)*log (1+h)+(1-h)*log (1-h))/2
def slope (h : ℝ) := h / √(1-h^2) - (log (1+h)-log (1-h))/2

theorem gap_deriv {h : ℝ} (a : 0 ≤ h) (b : h < 1) : HasDerivAt gap (slope h) h := by
  have hp : 0 < 1+h := by linarith
  have hm : 0 < 1-h := by linarith
  have d : 0 < 1-h^2 := by nlinarith
  have p := (hasDerivAt_id' h).const_add (1:ℝ)
  have m := (hasDerivAt_id' h).const_sub (1:ℝ)
  have s := (((hasDerivAt_id' h).pow 2).const_sub (1:ℝ)).sqrt d.ne'
  convert (s.const_sub (1:ℝ)).sub (((p.mul (p.log hp.ne')).add (m.mul (m.log hm.ne'))).div_const 2) using 1
  unfold slope
  have := sqrt_pos.2 d
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem slope_deriv {h : ℝ} (a : 0 ≤ h) (b : h < 1) :
    HasDerivAt slope ((1 - √(1-h^2))/(√(1-h^2))^3) h := by
  have hp : 0 < 1+h := by linarith
  have hm : 0 < 1-h := by linarith
  have d : 0 < 1-h^2 := by nlinarith
  have p := (hasDerivAt_id' h).const_add (1:ℝ)
  have m := (hasDerivAt_id' h).const_sub (1:ℝ)
  have s := (((hasDerivAt_id' h).pow 2).const_sub (1:ℝ)).sqrt d.ne'
  have hs := sqrt_pos.2 d
  convert ((hasDerivAt_id' h).div s hs.ne').sub (((p.log hp.ne').sub (m.log hm.ne')).div_const 2) using 1
  have e : (1+h)*(1-h) = √(1-h^2)^2 := by rw [sq_sqrt d.le]; ring
  rw [show (1:ℝ)/(1+h) - -1/(1-h) = 2/√(1-h^2)^2 by rw [← e];field_simp;ring]
  norm_num [Pi.pow_apply]
  field_simp
  nlinarith [sq_sqrt d.le]

lemma grows {f g : ℝ → ℝ} {h : ℝ} (a : 0 ≤ h) (zero : f 0 = 0)
    (hd : ∀ x ∈ Icc 0 h, HasDerivAt f (g x) x) (hp : ∀ x ∈ Icc 0 h, 0 ≤ g x) :
    0 ≤ f h := by
  have m : MonotoneOn f (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact hp x (interior_subset hx)
  exact zero ▸ m (left_mem_Icc.mpr a) (right_mem_Icc.mpr a) a

theorem binary {h : ℝ} (a : 0 ≤ h) (b : h ≤ 1) :
    ((1+h)*log (1+h)+(1-h)*log (1-h))/2 ≤ 1 - √(1-h^2) := by
  rcases b.eq_or_lt with eq|lt
  · subst h
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply sub_nonneg.mp
  change 0 ≤ gap h
  apply grows (g := slope) a (by simp [gap])
  · exact fun x hx => gap_deriv hx.1 (hx.2.trans_lt lt)
  · intro x hx
    apply grows (g := fun t => (1 - √(1-t^2))/(√(1-t^2))^3) hx.1 (by simp [slope])
    · exact fun t ht => slope_deriv ht.1 ((ht.2.trans hx.2).trans_lt lt)
    · intro t ht
      exact div_nonneg (sub_nonneg.mpr (sqrt_le_one.mpr (by nlinarith))) (by positivity)

#print axioms gap_deriv
#print axioms slope_deriv
#print axioms binary
end WireBend
