import ReservoirLimit
import Mathlib.Analysis.MeanInequalities

/- Normalized traces on the singular values. No invertibility is needed.
   Forward interpolation uses mass at most one. The reverse step uses
   mass exactly one and never applies a power to a signed eigenvalue. -/
noncomputable section
open Real Finset
open scoped BigOperators
namespace PortMoment
variable {S : Type} [Fintype S]

def moment (x : S → ℝ) (a : ℝ) := (∑ i, (x i)^a) / Fintype.card S

theorem mix (x : S → ℝ) (hx : ∀ i, 0 ≤ x i)
    {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p) :
    moment x (a+b) ≤ (moment x a)^(1-p⁻¹) * (moment x (a+b*p))^p⁻¹ := by
  have h := Real.compact_inner_le_weight_mul_Lp_of_nonneg univ hp
    (w := fun i => x i ^ a) (f := fun i => x i ^ b)
    (fun i => Real.rpow_nonneg (hx i) _) (fun i => Real.rpow_nonneg (hx i) _)
  have e (i : S) : x i ^ a * x i ^ b = x i ^ (a+b) :=
    (rpow_add' (hx i) (by linarith : a+b ≠ 0)).symm
  have f (i : S) : x i ^ a * (x i ^ b)^p = x i ^ (a+b*p) := by
    rw [← rpow_mul (hx i), ← rpow_add' (hx i) (by nlinarith)]
  simpa only [Finset.expect_eq_sum_div_card,card_univ,e,f,moment] using h

theorem smooth (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (mass : moment x 1 ≤ 1)
    {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    moment x (1+q^2) ≤ (moment x 2)^(q^2) := by
  have t : 1 ≤ (q^2)⁻¹ := by rw [one_le_inv₀ (by positivity)]; nlinarith
  have h := mix x hx (a := 1) (by norm_num) (b := q^2) (by positivity) t
  rw [inv_inv,mul_inv_cancel₀ (by positivity : q^2 ≠ 0),one_add_one_eq_two] at h
  have m (a : ℝ) : 0 ≤ moment x a := by
    exact div_nonneg (sum_nonneg fun i _ => rpow_nonneg (hx i) _) (by positivity)
  exact h.trans (mul_le_of_le_one_left (rpow_nonneg (m _) _)
    (rpow_le_one (m _) mass (by nlinarith)))

theorem overlap (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (mass : moment x 1 = 1)
    {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    1 ≤ (moment x r)^((1:ℝ)/(2-r)) * (moment x 2)^((1-r)/(2-r)) := by
  have a : 0 < 1-r := by linarith
  have b : 0 < 2-r := by linarith
  have t : 1 ≤ (2-r)/(1-r) := by rw [le_div_iff₀ a]; linarith
  have h := mix x hx lo a t
  rwa [show r+(1-r) = 1 by ring,mass,
    show r+(1-r)*((2-r)/(1-r)) = 2 by field_simp; ring,
    inv_div,show 1 - (1-r)/(2-r) = 1/(2-r) by field_simp; ring] at h

def size (x : S → ℝ) (a : ℝ) := (moment x a)^(1/a)

theorem moment_nonneg (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (a : ℝ) :
    0 ≤ moment x a :=
  div_nonneg (sum_nonneg fun i _ => rpow_nonneg (hx i) _) (by positivity)

theorem forward (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (mass : moment x 1 ≤ 1)
    {q : ℝ} (lo : 0 < q) (hi : q < 1) {y : ℝ} (live : 0 < y)
    (s3 : y ≤ size x (1+q^2)) :
    2 * log y ≤ ReservoirLimit.theta q * log (moment x 2) := by
  have v := moment_nonneg x hx 2
  have h : y ≤ (moment x 2)^(q^2 * (1/(1+q^2))) := by
    rw [rpow_mul v]
    exact s3.trans (rpow_le_rpow (moment_nonneg x hx _) (smooth x hx mass lo hi)
      (by positivity))
  have l := log_le_log live h
  have pos : 0 < moment x 2 := by
    rcases v.eq_or_lt with e|e
    · rw [← e,zero_rpow (by positivity : q^2 * (1/(1+q^2)) ≠ 0)] at h
      exact False.elim ((not_lt_of_ge h) live)
    · exact e
  rw [log_rpow pos] at l
  unfold ReservoirLimit.theta
  convert mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

theorem reverse_size (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (mass : moment x 1 = 1)
    {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    (moment x 2)^(-((1-r)/r)) ≤ size x r := by
  have a := moment_nonneg x hx r
  have b := moment_nonneg x hx 2
  have t : 0 < 2-r := by linarith
  have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) (overlap x hx mass lo hi)
    (div_nonneg t.le lo.le)
  rw [one_rpow,mul_rpow (rpow_nonneg a _) (rpow_nonneg b _),← rpow_mul a,← rpow_mul b,
    show 1/(2-r)*((2-r)/r) = 1/r by field_simp,
    show (1-r)/(2-r)*((2-r)/r) = (1-r)/r by field_simp] at h
  have z : 0 < (moment x 2)^((1-r)/r) := pos_of_mul_pos_right
    (zero_lt_one.trans_le h) (rpow_nonneg a _)
  rw [rpow_neg b, inv_le_iff_one_le_mul₀ z]
  exact h

theorem effect (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ 1)
    (mass : 1/2 ≤ moment x 1) {p : ℝ} (lo : 0 < p) (hi : p < 1) :
    (1/2:ℝ)^(1/p) ≤ size x p := by
  apply rpow_le_rpow (by norm_num) _ (by positivity)
  apply mass.trans
  unfold moment
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  exact rpow_le_rpow_of_exponent_ge' (hx i) (cap i) lo.le hi.le

theorem error_floor (x g : S → ℝ) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ 1)
    (half : 1/2 ≤ moment x 1) (hg : ∀ i, 0 ≤ g i) (mass : moment g 1 = 1)
    {p r e : ℝ} (pl : 0 < p) (ph : p < 1) (rl : 0 < r) (rh : r < 1)
    (s4 : size x p * size g r ≤ e) :
    (1/2:ℝ)^(1/p) * (moment g 2)^(-((1-r)/r)) ≤ e :=
  (mul_le_mul (effect x hx cap half pl ph) (reverse_size g hg mass rl rh)
    (rpow_nonneg (moment_nonneg g hg _) _) (rpow_nonneg (moment_nonneg x hx _) _)).trans s4

#print axioms mix
#print axioms smooth
#print axioms overlap
#print axioms forward
#print axioms reverse_size
#print axioms effect
#print axioms error_floor
end PortMoment
