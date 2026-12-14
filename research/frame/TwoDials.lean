import MixedPort

/- Pairing two tests after an arbitrary change of eigenbasis. -/
noncomputable section
open Real Finset

namespace TwoDials
variable {ι : Type} [Fintype ι] [Nonempty ι]

def mean (f : ι → ℝ) (p : ℝ) : ℝ :=
  ((∑ i, f i ^ p) / (Fintype.card ι : ℝ)) ^ (1/p)

theorem endpoint {p r : ℝ} (hp : p < 1) (hr : r < 1) :
    1 - (1-p)/(√((1-p)*(1-r)))^2 = -r/(1-r) := by
  rw [sq_sqrt (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hr.le))]
  have h := sub_pos.mpr hp
  have k := sub_pos.mpr hr
  field_simp
  ring

theorem pair {r : ℝ} (pos : 0 < r) (lt : r < 1)
    (z : ι → ι → ℝ) (x b : ι → ℝ)
    (hz : ∀ i j, 0 ≤ z i j) (hx : ∀ i, 0 < x i) (hb : ∀ i, 0 ≤ b i)
    (rows : ∀ i, ∑ j, z i j = 1) (cols : ∀ j, ∑ i, z i j = 1) :
    mean x (-r/(1-r)) * mean b r ≤
    (∑ i, ∑ j, z i j * (b j * x i)) / (Fintype.card ι : ℝ) := by
  have card : (0:ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have nr := sub_pos.mpr lt
  have p : 1 < r⁻¹ := (one_lt_inv₀ pos).2 lt
  let v := -r/(1-r)
  have vv : 1/(1-r⁻¹) = v := by
    dsimp [v]
    have := sub_ne_zero.mpr lt.ne
    field_simp
    ring
  have h := MixedPort.split p (fun k : ι × ι => z k.1 k.2 / Fintype.card ι)
    (fun k => b k.2) (fun k => x k.1)
    (fun k => div_nonneg (hz _ _) card.le) (fun k => hb _) (fun k => hx _)
  have swap (t : ι → ι → ℝ) :
      ∑ i, ∑ j, z i j / (Fintype.card ι : ℝ) * t i j =
      (∑ i, ∑ j, z i j * t i j) / (Fintype.card ι : ℝ) := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  simp only [inv_inv, vv, Fintype.sum_prod_type] at h
  rw [swap (fun _ j => b j ^ r), swap (fun i _ => x i ^ v),
      swap (fun i j => b j * x i)] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, rows, cols, one_mul] at h
  let X := (∑ i, x i ^ v) / (Fintype.card ι : ℝ)
  have xp : 0 < X := by unfold X; exact div_pos (sum_pos (fun i _ => rpow_pos_of_pos (hx i) _) univ_nonempty) card
  have a := rpow_le_rpow
    (div_nonneg (sum_nonneg (fun i _ => rpow_nonneg (hb i) r)) card.le) h
    (show 0 ≤ 1/r by positivity)
  have yp : 0 ≤ (∑ i, ∑ j, z i j * (b j * x i)) / (Fintype.card ι : ℝ) :=
    div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hz _ _) (mul_nonneg (hb _) (hx _).le)) card.le
  rw [mul_rpow (rpow_nonneg xp.le _) (rpow_nonneg yp _), ← rpow_mul xp.le, ← rpow_mul yp,
      show r*(1/r) = 1 by field_simp, rpow_one] at a
  unfold mean
  refine (mul_le_mul_of_nonneg_left a (rpow_nonneg xp.le (1/v))).trans_eq ?_
  rw [← mul_assoc, ← rpow_add xp, show 1/v+(1-r)*(1/r) = 0 by unfold v;field_simp;ring,
    rpow_zero, one_mul]

#print axioms endpoint
#print axioms pair
end TwoDials
