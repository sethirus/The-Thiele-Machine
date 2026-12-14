import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/- Scalar and finite-sequence deductions in the proposed lifetime proof.
   The matrix logarithm and channel comparisons are separate obligations. -/
noncomputable section
open Real Finset
namespace TwoBudgets

theorem tilt {g x y c : ℝ} (hg : 0 < g) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (test : -g*x - log (1-y+y*exp (-g)) ≤ c) :
    (1-g/2)*y - c/g ≤ x := by
  have q : exp (-g) ≤ 1-g+g^2/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have t : 0 ≤ 1-g+g^2/2 := by nlinarith [sq_nonneg (g-1)]
    nlinarith [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hg.le) t,
      sq_nonneg (g^2)]
  have z : 0 < 1-y+y*exp (-g) := by
    rcases hy.eq_or_lt with e|l
    · simp [← e]
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos l (exp_pos _))
  have h := log_le_sub_one_of_pos z
  rw [sub_le_comm, le_div_iff₀ hg]
  nlinarith [mul_le_mul_of_nonneg_left q hy]

/-- f and j are the mean tangent gaps at the two dial settings s and g/4.
    D is the initial divergence, M the comparison after washing both entries.
    The conclusion bounds the comparison after asymmetric washing. -/
theorem mirror {s g b c f j h x y D M target : ℝ}
    (hs : 0 < s) (hg : 0 < g) (hb : 0 < b) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (bend : f = b*y) (small : s^2*j ≤ (g/4)^2*f)
    (linear : g/4*h ≤ c+2*j)
    (binary : -g*x - log (1-y+y*exp (-g)) ≤ c)
    (both : -s^2*h + b*x ≤ D-M)
    (scale : target ≤ M+(1-g)*f) :
    target ≤ D + (4*s^2+b)/g*c := by
  have first : s^2*h ≤ 4*s^2/g*c + g/2*f := by
    apply le_of_mul_le_mul_left _ hg
    have eq : g*(4*s^2/g*c) = 4*s^2*c := by field_simp
    linarith [mul_le_mul_of_nonneg_left linear (sq_nonneg s)]
  have t := mul_le_mul_of_nonneg_left (tilt hg hy hy' binary) hb.le
  rw [bend] at first scale
  have eq : (4*s^2+b)/g*c = 4*s^2/g*c + b*(c/g) := by ring
  rw [eq]
  linarith

theorem accumulate (n : ℕ) (d e : ℕ → ℝ) (k : ℝ) (init : d 0 = 0)
    (step : ∀ i < n, d (i+1) ≤ d i + k*(e (i+1)-e i)) :
    d n ≤ k*(e n - e 0) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    linarith [step n (by omega), ih (fun i h => step i (by omega))]

/-- If two labelled events of total weight w lose at most half the
    required mass when truncated, convert divergence to a loss floor. -/
theorem spill {δ a k w r v C : ℝ}
    (δpos : 0 < δ) (lower : δ/2 ≤ r) (rw' : r ≤ w)
    (wmax : w ≤ 2) (vp : 0 < v) (vw : v ≤ w)
    (comparison : r*log (w/v) - w*log 2 ≤ 4*a*k*(C+log 2)) :
    let B := 8*a*k/δ
    let A := δ/2 * exp (-(B+4/δ)*log 2)
    A*exp (-B*C) ≤ v := by
  intro B A
  have wp := vp.trans_le vw
  have lw : 0 ≤ log (w/v) := log_nonneg ((one_le_div vp).mpr vw)
  have upper : log (w/v) ≤ (B+4/δ)*log 2 + B*C := by
    apply le_of_mul_le_mul_left _ δpos
    have e : δ*((B+4/δ)*log 2 + B*C) = (8*a*k+4)*log 2+8*a*k*C := by
      unfold B; field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_right lower lw,
      mul_le_mul_of_nonneg_right wmax (log_nonneg (show 1 ≤ (2:ℝ) by norm_num))]
  have h : exp (-(B+4/δ)*log 2 + -B*C) ≤ v/w := by
    rw [← le_log_iff_exp_le (div_pos vp wp), log_div vp.ne' wp.ne']
    rw [log_div wp.ne' vp.ne'] at upper
    linarith
  unfold A
  rw [mul_assoc, ← exp_add]
  exact (mul_le_mul_of_nonneg_right (lower.trans rw') (exp_pos _).le).trans
    (by rw [mul_comm];exact (le_div_iff₀ wp).mp h)

/-- Two decreasing resources. The loss rate of the first is controlled
    by the amount of the second consumed on that very step. -/
theorem logarithmic (T : ℕ) (pos : 0 < T) (m u : ℕ → ℝ)
    (A B : ℝ) (a : 0 < A) (mass : m 0 - m T ≤ 1/2)
    (loss : ∀ i < T, A*exp (-B*(u i-u (i+1))) ≤ m i-m (i+1)) :
    T * log (2*A*T) ≤ B*(u 0-u T) := by
  have tp : 0 < (T:ℝ) := by exact_mod_cast pos
  have point : ∀ i ∈ range T,
      log (2*A*T) + 1 ≤ 2*T*(m i-m (i+1)) + B*(u i-u (i+1)) := by
    intro i hi
    have t := add_one_le_exp (log (2*A*T) + -B*(u i-u (i+1)))
    rw [exp_add, exp_log (by positivity)] at t
    linarith [mul_le_mul_of_nonneg_left (loss i (mem_range.mp hi)) (show 0 ≤ 2*(T:ℝ) by positivity)]
  have h := sum_le_sum point
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub', sum_range_sub'] at h
  linarith [mul_le_mul_of_nonneg_left mass tp.le]

/-- Exact numerical sufficient condition for the asymptotic upper bound. -/
theorem upper {t n A B : ℝ} (tn : 0 ≤ t) (hn : 1 < n)
    (a : 0 < A) (b : 0 ≤ B) (large : -4*log (2*A) ≤ log n)
    (bound : t*log (2*A*t) ≤ B*(n+1)) :
    t ≤ max 2 (8*B)*n/log n := by
  have np : 0 < n := by linarith
  rw [le_div_iff₀ (log_pos hn)]
  rcases le_total t (√n) with lo|hi
  · have sp := sqrt_pos.mpr np
    have z := log_le_sub_one_of_pos sp
    have r := log_pow (√n) 2
    rw [sq_sqrt np.le] at r
    norm_num at r
    have l : log n ≤ 2*√n := by linarith
    calc
      t * log n ≤ √n * (2 * √n) := mul_le_mul lo l (log_pos hn).le sp.le
      _ = 2*n := by nlinarith [sq_sqrt np.le]
      _ ≤ max 2 (8*B)*n := mul_le_mul_of_nonneg_right (le_max_left _ _) np.le
  · have tp := (sqrt_pos.mpr np).trans_le hi
    have l := log_le_log (sqrt_pos.mpr np) hi
    rw [log_sqrt np.le] at l
    rw [log_mul (by positivity) tp.ne'] at bound
    have r : log n ≤ 4*(log (2*A)+log t) := by linarith
    have h := mul_le_mul_of_nonneg_left r tn
    have h' := mul_le_mul_of_nonneg_right (le_max_right 2 (8*B)) np.le
    nlinarith [mul_le_mul_of_nonneg_left hn.le b]

#print axioms tilt
#print axioms mirror
#print axioms accumulate
#print axioms spill
#print axioms logarithmic
#print axioms upper
end TwoBudgets
