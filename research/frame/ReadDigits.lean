import ReadExample

/- Exact rational comparisons for the four ages. Keep the exponents
   natural throughout the integer check, even on the smallest charge. -/
noncomputable section
open Real
namespace ReadDigits

def valid (d x y B u : ℕ) : Prop :=
  x^(d+3) * 10^d ≤ 9^d * 1000000^(d+3) ∧
  y^(d+3) * 10^d ≤ 1^d * 1000000^(d+3) ∧
  B * 1000000^(d+3) ≤ (x+y)^(d+3) * 10000 ∧
  2^3000 * 10000^1000 ≤ B^1000 * 2^(u*d)

theorem digits :
    valid 7 928901 199526 33476 180 ∧
    valid 37 907140 118850 27907 42 ∧
    valid 157 901779 104411 26841 11 ∧
    valid 637 900444 101085 26586 3 := by
  unfold valid
  decide +kernel

def mass (r : ℝ) := (9/10:ℝ)^r + (1/10:ℝ)^r
def price (r : ℝ) := (1-r)/r * log 2 - (1/r)*log (mass r)

theorem root {d x a : ℕ} (h : x^(d+3) * 10^d ≤ a^d * 1000000^(d+3)) :
    (x:ℝ)/1000000 ≤ ((a:ℝ)/10)^((d:ℝ)/(d+3)) := by
  apply le_of_pow_le_pow_left₀ (n := d+3) (by omega) (by positivity)
  rw [← rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity),rpow_natCast,div_pow,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem small {d x y B u : ℕ} (v : valid d x y B u) (h : 0 < d) (b : 0 < B) :
    price ((d:ℝ)/(d+3)) ≤ (u:ℝ)/1000 * log 2 := by
  obtain ⟨hx,hy,hz,hu⟩ := v
  let A := mass ((d:ℝ)/(d+3))
  have pos : 0 < A := by unfold A mass; positivity
  have lower : ((x:ℝ)+y)/1000000 ≤ A := by
    rw [add_div]
    unfold A mass
    simpa using add_le_add (root hx) (root hy)
  have raised : (B:ℝ)/10000 ≤ A^(d+3) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) lower (d+3))
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hz
  have last : (2:ℝ)^3000 ≤ ((B:ℝ)/10000)^1000 * 2^(u*d) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast hu
  have s := log_le_log (by positivity) (last.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) raised 1000) (by positivity)))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at s
  push_cast at s
  change (1-(d:ℝ)/(d+3))/((d:ℝ)/(d+3))*log 2 - 1/((d:ℝ)/(d+3))*log A ≤ _
  field_simp
  linarith only [s]

end ReadDigits
#print axioms ReadDigits.digits
#print axioms ReadDigits.root
#print axioms ReadDigits.small
