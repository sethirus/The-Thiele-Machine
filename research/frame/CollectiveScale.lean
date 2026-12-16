import CollectiveReadout

/- The cubic remainder of the one-wire estimate stays sublinear at
   quadratic width. The cutoff is fixed before k goes to infinity. -/
noncomputable section
open Real Filter Finset CollectiveTilt CollectiveRate CollectiveWindow
open scoped Topology
namespace CollectiveScale

variable {q B L d : ℝ} {N : ℕ → ℕ}

def cap (B : ℝ) (k : ℕ) := B * √k

theorem negligible (a : 0 < q) (b : q < 1) (hb : 0 < B)
    (width : ∀ᶠ k in atTop, k^2 ≤ N k) :
    Tendsto (fun k : ℕ => residue q (cap B k) (N k) / k) atTop (𝓝 0) := by
  have h : 0 < 1-q^2 := by nlinarith
  let C := 4*(q*B/(1-q^2))^3/3
  have hi : Tendsto (fun k : ℕ => C/√k) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards with k
    unfold residue cap
    positivity
  filter_upwards [width, eventually_gt_atTop 0] with k w pos
  have p : (0:ℝ) < k := by positivity
  have r : 0 < √(k:ℝ) := by positivity
  have big : (k:ℝ) ≤ √(N k:ℝ) := by
    rw [Real.le_sqrt p.le (by positivity)]
    exact_mod_cast w
  unfold residue cap
  calc
    _ ≤ 4*(q*(B*√k)/(1-q^2))^3/(3*k)/k := by gcongr
    _ = _ := by
      unfold C
      field_simp
      ring_nf
      simp only [show √(k:ℝ)^4 = (k:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt p.le]]

theorem decay (a : 0 < q) (b : q < 1) (hb : 0 < B) (l : 0 < L)
    (width : ∀ᶠ k in atTop, k^2 ≤ N k) (m : ℕ) {G : ℕ → ℝ}
    (scale : Tendsto (fun k : ℕ => G k/k) atTop (𝓝 (2*log 2)))
    (target : d < ∑ i ∈ range m, AgeSeries.term (q^2) i)
    (high : log 2 * d < L * B^2) :
    ∀ᶠ k in atTop, 0 ≤ G k ∧ residue q (cap B k) (N k) ≤ L * G k ∧
      bound q (cap B k) (G k) L (N k) m ≤ ((m:ℝ)+1) * exp (-(k*log 2*d)) := by
  let S := ∑ i ∈ range m, price (q^2) i
  let r (k : ℕ) := residue q (cap B k) (N k)
  have ln : 0 < log 2 := log_pos (by norm_num)
  have eq : (∑ i ∈ range m, AgeSeries.term (q^2) i) = 2*S := by
    unfold S price
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  have t : log 2 * d < S * (2*log 2) - m * 0 := by
    rw [eq] at target
    linarith [mul_lt_mul_of_pos_left target ln]
  have rem : Tendsto (fun k : ℕ => r k / k) atTop (𝓝 0) := negligible a b hb width
  have one := ((scale.const_mul S).sub (rem.const_mul (m:ℝ))).eventually_const_lt t
  have two := rem.eventually_lt_const (sub_pos.mpr high)
  have small := rem.eventually_lt (scale.const_mul L) (by positivity)
  filter_upwards [one,two,small,scale.eventually_const_lt (show 0 < 2*log 2 by positivity),
      eventually_gt_atTop 0] with k u v w z kp
  have p : (0:ℝ) < k := by positivity
  change log 2 * d < S * (G k / k) - m * (r k / k) at u
  change r k / k < L * (G k / k) at w
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, lt_div_iff₀ p] at u
  rw [div_lt_iff₀ p] at v
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right p] at w
  rw [lt_div_iff₀ p,zero_mul] at z
  refine ⟨z.le, w.le, ?_⟩
  have e : cap B k ^ 2 = B^2*k := by rw [cap,mul_pow,sq_sqrt p.le]
  rw [bound,add_mul,one_mul,add_comm (_ * exp _)]
  apply add_le_add
  · rw [exp_le_exp]
    change ↑m*r k - S*G k ≤ _
    linarith
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp, e]
  change r k - _ ≤ _
  linarith

end CollectiveScale
#print axioms CollectiveScale.negligible
#print axioms CollectiveScale.decay
