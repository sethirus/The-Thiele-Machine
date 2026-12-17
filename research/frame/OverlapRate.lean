import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- The two constructors are the image of ch22_toll.cost.
   A price need not be minimal. -/
namespace OverlapRate
inductive Price : ℕ → ℕ → ℕ → Prop where
  | one (p) : Price 1 (p+1) 1
  | split {m g p u v w} : Price m (p+2) u → Price m (p+1) v → Price g (p+1) w →
      Price (m+g) (p+2) (u+v+w)

open Real

theorem split_bound {a b r d x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (hd : 1 ≤ d) (hu : a ^ (1-d) ≤ 1+r) (hv : b ^ (1-d) ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^d ≤ (1+r)*x^d + r*y^d := by
  have scale (s z : ℝ) (hs : 0 < s) (hz : 0 ≤ z) :
      s * (z/s)^d = s^(1-d)*z^d := by
    rw [Real.div_rpow hz hs.le, Real.rpow_sub hs, Real.rpow_one]
    ring
  have h := (convexOn_rpow hd).2 (show x/a ∈ Set.Ici (0:ℝ) from div_nonneg hx ha.le)
    (show y/b ∈ Set.Ici (0:ℝ) from div_nonneg hy hb.le) ha.le hb.le hab
  simp only [smul_eq_mul, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at h
  rw [scale a x ha hx, scale b y hb hy] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hx _))
    (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hy _)))

theorem lower {n s t : ℕ} (P : Price n s t)
    {a b r d : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hu : a ^ (1-d) ≤ 1+r) (hv : b ^ (1-d) ≤ r) :
    (n:ℝ)^d ≤ t * r^(s-1) := by
  induction P with
  | one p =>
    simp only [Nat.cast_one, Real.one_rpow, one_mul]
    exact one_le_pow₀ hr
  | @split m g p u v w _ _ _ A B C =>
    simp only [Nat.cast_add, Nat.add_sub_cancel, Nat.reduceSubDiff, pow_succ] at *
    have H := split_bound ha hb hab hd hu hv (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg g)
    nlinarith only [H, A, mul_le_mul_of_nonneg_left B (show 0 ≤ r by linarith),
      mul_le_mul_of_nonneg_left C (show 0 ≤ r by linarith)]

theorem dispersion {n s t : ℕ} (P : Price n s t)
    {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1) :
    (n:ℝ)^(1+1/q) ≤ t * r^(s-1) := by
  have hr0 : 0 < r := by linarith
  have e (x : ℝ) (hx : 0 < x) : (x^(-q))^(1-(1+1/q)) = x := by
    rw [← Real.rpow_mul hx.le, show -q*(1-(1+1/q)) = 1 by field_simp; ring,
        Real.rpow_one]
  exact lower P (by positivity) (by positivity) (add_comm _ _ |>.trans root) hr
    (by simp; positivity) (e _ (by positivity)).le (e _ hr0).le

theorem atWall {s extra t : ℕ} (P : Price (2^s) (s+1+extra) t)
    {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1) :
    ((2:ℝ)^(1+1/q)/r)^s ≤ (t:ℝ) * r^extra := by
  have H := dispersion P hq hr root
  have hr0 : 0 < r := by linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, show s+1+extra-1 = extra+s by omega,
      pow_add, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (s:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at H
  rw [div_pow, div_le_iff₀ (by positivity)]
  simpa only [mul_assoc] using H

theorem unrestricted {n s t : ℕ} (P : Price n (2*s) t) :
    (n:ℝ)^4 ≤ (t:ℝ)^3 * ((417:ℝ)/400)^(3*(2*s-1)) := by
  have weight (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (h : 1/a ≤ c^3) :
      a^(1-(4/3:ℝ)) ≤ c := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) hc
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
    rw [Real.rpow_neg ha.le, Real.rpow_one]
    simpa [one_div] using h
  have H := lower P (a:=11737/100000) (b:=88263/100000) (r:=417/400)
    (d:=4/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (weight _ _ (by norm_num) (by norm_num) (by norm_num))
    (weight _ _ (by norm_num) (by norm_num) (by norm_num))
  have J := pow_le_pow_left₀ (by positivity) H 3
  rw [← Real.rpow_mul_natCast (by positivity), mul_pow, ← pow_mul, mul_comm (2*s-1)] at J
  norm_num at J
  exact J

#print axioms lower
#print axioms atWall
#print axioms unrestricted
end OverlapRate

namespace OverlapRate
open Real Filter
open scoped Topology

/-- At the wall an exponential speedup forces linear extra support
    even if the supporting penny play is shorter than the mixed one. -/
theorem loss {s b t u : ℕ} (P : Price (2^s) (s+1+b) u) (hu : u ≤ t)
    {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1) :
    s * log ((2:ℝ)^(1+1/q)/r) ≤ log t + b * log r := by
  have hr0 : 0 < r := by linarith
  have H : ((2:ℝ)^(1+1/q)/r)^s ≤ (t:ℝ)*r^b :=
    (atWall P hq hr root).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity))
  have hp : 0 < ((2:ℝ)^(1+1/q)/r)^s := by positivity
  have ht : (t:ℝ) ≠ 0 := left_ne_zero_of_mul (hp.trans_le H).ne'
  have L := Real.log_le_log hp H
  rwa [Real.log_pow, Real.log_mul ht (by positivity), Real.log_pow] at L

theorem sparse {b t : ℕ → ℕ} {q r : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (root : r^(-q) + (1+r)^(-q) = 1)
    (route : ∀ s, ∃ u, Price (2^s) (s+1+b s) u ∧ u ≤ t s)
    (thin : Tendsto (fun s ↦ (b s:ℝ)/s) atTop (𝓝 0))
    {upper : ℕ → ℝ} (cap : ∀ s, log (t s) / s ≤ upper s)
    (penny : Tendsto upper atTop (𝓝 (log ((2:ℝ)^(1+1/q)/r)))) :
    Tendsto (fun s ↦ log (t s) / (s:ℝ)) atTop (𝓝 (log ((2:ℝ)^(1+1/q)/r))) := by
  have L := tendsto_const_nhds (x:=log ((2:ℝ)^(1+1/q)/r)) |>.sub (thin.mul_const (log r))
  rw [zero_mul, sub_zero] at L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L penny _ (Eventually.of_forall cap)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  obtain ⟨u,P,U⟩ := route s
  have H := loss P U hq hr root
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ hs', sub_mul, mul_right_comm ((b s:ℝ)/s), div_mul_cancel₀ _ hs'.ne']
  linarith

#print axioms loss
#print axioms sparse
end OverlapRate
