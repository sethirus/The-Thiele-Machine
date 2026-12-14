import AgeRead

noncomputable section
open Finset AgeRisk AgeRead Real
namespace AgeRate
variable {q : ℝ} {r : ℕ}

def alpha (q : ℝ) := -(log (1-q^2))/2

theorem positive (lo : 0 < q) (hi : q < 1) : 0 < alpha q := by
  have z := Real.log_neg (show 0 < 1-q^2 by nlinarith) (by nlinarith)
  unfold alpha
  linarith

theorem power (lo : 0 < q) (hi : q < 1) (r : ℕ) :
    (root q)^r = exp (-(r * alpha q)) := by
  have e : root q = exp (-alpha q) := by
    apply Real.log_injOn_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.exp_pos _)
    rw [log_sqrt (by nlinarith), log_exp,alpha]
    ring
  rw [e,← Real.exp_nat_mul,mul_neg]

theorem faster (lo : 0 < q) (hi : q < 1) :
    alpha q < alpha q + alpha (q^2) :=
  lt_add_of_pos_right _ (positive (by positivity) (by nlinarith))

/- Requiring two extra wires per delivery only affects the prefactor.
   No convergence of the feedback chain is assumed. -/
theorem suffix (lo : 0 < q) (hi : q < 1) {eps : ℝ} (_low : 0 < eps)
    (cap : eps < 1) (r L : ℕ)
    (wide : log (4/(1-eps)) < r * alpha q)
    (within : (L:ℝ) ≤ ((1-eps)/4) * exp (r * (alpha q + alpha (q^2)))) :
    eps < yes q r L true - yes q r L false := by
  have l : 0 < q^2 := by positivity
  have u : q^2 < 1 := by nlinarith
  have small : root q ^ r < (1-eps)/4 := by
    rw [power lo hi, Real.exp_neg]
    have d : 0 < 1-eps := by linarith
    have p := (Real.log_lt_iff_lt_exp (div_pos (by norm_num) d)).mp wide
    rw [div_lt_iff₀ (by linarith : 0 < 1-eps)] at p
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have other : (L:ℝ)*(root q * root (q^2))^r ≤ (1-eps)/4 := by
    rw [mul_pow,power lo hi,power l u,← Real.exp_add,
        show -((r:ℝ)*alpha q) + -(r*alpha (q^2)) = -(r*(alpha q+alpha (q^2))) by ring,
        Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr within
  apply lt_of_lt_of_le _ (separate lo hi r L)
  linarith

#print axioms positive
#print axioms power
#print axioms faster
#print axioms suffix
end AgeRate
