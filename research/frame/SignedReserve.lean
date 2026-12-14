import ReservoirLimit
import Mathlib.Analysis.Complex.ExponentialBounds

/- Scalar deduction for the two normalized signs. No channel assumptions
   are smuggled into the rate comparison. The matrix step and the echo
   bound needed for the application are identified in signed_reserve.md. -/
noncomputable section
open Real
namespace SignedReserve

theorem split {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    y * log y ≤ x * log x + 1/2 := by
  have hx := hy.trans h
  by_cases ge : 1 ≤ y
  · have a := mul_le_mul h (log_le_log (by linarith) h)
      (log_nonneg ge) hx
    linarith
  have b : y * log y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hy (log_nonpos hy (by linarith))
  rcases hx.eq_or_lt with z | pos
  · rw [← z]; linarith
  have c := log_le_sub_one_of_pos (show 0 < 1/(2*x) by positivity)
  rw [one_div, log_inv, log_mul (by norm_num) pos.ne'] at c
  have d := mul_le_mul_of_nonneg_left c hx
  have e := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [mul_sub, show x*(2*x)⁻¹ = 1/2 by field_simp] at d
  nlinarith

theorem normalize {t : ℝ} (pos : 0 < t) :
    -(t*log t) ≤ 1/2 ∧ -(t*log t) ≤ 1-t := by
  have c := split (y := 0) le_rfl pos.le
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr pos)) pos.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ pos.ne'] at e
  constructor <;> linarith

/-- Averages over complete eigenvalue lists, with the surviving list
    normalized again. Zeros are allowed in both lists. -/
theorem cancel {n : ℕ} (pos : 0 < n) (x y : Fin n → ℝ)
    {t : ℝ} (pt : 0 < t) (remain : ∑ j, y j = n)
    (py : ∀ j, 0 ≤ y j) (dom : ∀ j, t*y j ≤ x j) :
    t*((∑ j, y j*log (y j))/n) ≤ ((∑ j, x j*log (x j))/n)+1/2-t*log t := by
  have aux (j : Fin n) :
      t*(y j*log (y j)) + t*log t*y j ≤ x j*log (x j) + 1/2 := by
    have u := split (mul_nonneg pt.le (py j)) (dom j)
    rcases (py j).eq_or_lt with z | hp
    · simpa [← z] using u
    rw [log_mul pt.ne' hp.ne'] at u
    linarith
  have r := Finset.sum_le_sum (s := Finset.univ) (fun j _ => aux j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, remain, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at r
  have h : (0:ℝ) < n := by exact_mod_cast pos
  field_simp
  linarith

/-- Half of the votes agree on six positions. Renormalizing the
    remaining half raises its weighted deficit by strictly over 1/2. -/
theorem correction :
    (log 4 + log (2/3))/2 + 1/2 < log 8/2 := by
  have h : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three
  have e : log 8 = log 4 + log (2/3) + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

theorem uniform {a H d k z w : ℝ} (pa : 0 ≤ a) (dd : d ≤ 1)
    (kz : 0 ≤ k) (cap : a*(H+k)+1 ≤ H) (start : z ≤ H)
    (step : w ≤ a*(z+d*k)+d) : w ≤ H := by
  have c := mul_le_of_le_one_left kz dd
  linarith [mul_le_mul_of_nonneg_left (add_le_add start c) pa]

theorem slack {d e w M r : ℝ} (pe : 0 < e) (de : e ≤ d) (cap : w+r ≤ M*e) :
    (d*w + r*(d-e))/e ≤ w + M*(d-e) := by
  rw [div_le_iff₀ pe]
  nlinarith [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr de)]

def costOf (d e w a : ℝ) := (d*w + a⁻¹*(d-e))/e

theorem pair {d b e a z u v : ℝ}
    (pa : 0 < a) (ha : a ≤ 1) (pe : 0 < e) (eb : e ≤ b) (bd : b ≤ d)
    (hz : 0 ≤ z) (pre : b*u ≤ d*z+d/2+(d-b))
    (post : e*v ≤ a*d*z+d/2+(d-e)) :
    u ≤ costOf d e (z+1/(2*a)) a ∧ v ≤ a*costOf d e (z+1/(2*a)) a := by
  have hh : 0 < b := pe.trans_le eb
  have hd := hh.trans_le bd
  have h : 1 ≤ a⁻¹ := one_le_inv₀ pa |>.mpr ha
  have before : d*z+d/2+(d-b) ≤ d*(z+1/(2*a))+a⁻¹*(d-e) := by
    rw [show 1/(2*a) = a⁻¹/2 by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left h hd.le,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (eb.trans bd))]
  unfold costOf
  constructor
  · rw [le_div_iff₀ pe]
    rcases le_total 0 u with hu | hu
    · exact (mul_le_mul_of_nonneg_left eb hu).trans (by linarith)
    · exact (mul_nonpos_of_nonpos_of_nonneg hu pe.le).trans
        (by nlinarith [mul_nonneg hd.le hz])
  · rw [← mul_div_assoc, le_div_iff₀ pe, mul_comm v]
    refine post.trans_eq ?_
    field_simp

def account (budget d : ℕ → ℝ) (f M : ℝ) (i : ℕ) :=
  budget i - i*f + M*d i

theorem limit {T : ℕ} (pos : 0 < T) (d h budget : ℕ → ℝ)
    {A B a f M : ℝ} (pa : 0 < a) (lt : a < 1) (pA : 0 < A) (pB : 0 ≤ B)
    (start : d 0 ≤ 1) (finish : 0 ≤ d T)
    (dec : ∀ i < T, 0 < d (i+1) ∧ d (i+1) ≤ d i)
    (cap : ∀ i < T, h i + (budget i - budget (i+1)) + f + a⁻¹ ≤ M*d (i+1))
    (smooth : ∀ i < T, h (i+1) ≤ a * (costOf (d i) (d (i+1))
      (h i + (budget i - budget (i+1)) + f) a))
    (loss : ∀ i < T, A * exp (-B * (costOf (d i) (d (i+1))
      (h i + (budget i - budget (i+1)) + f) a)) ≤ d i - d (i+1)) :
    T * log (A*T) ≤ B/(1-a) *
      ((budget 0 - budget T) + T*f + M*(d 0 - d T) + h 0 - h T) := by
  let s := account budget d f M
  have cost (i : ℕ) (hi : i < T) : costOf (d i) (d (i+1))
      (h i + (budget i - budget (i+1)) + f) a ≤ h i + (s i - s (i+1)) := by
    refine (slack (dec i hi).1 (dec i hi).2 (cap i hi)).trans_eq ?_
    simp only [s,account,Nat.cast_add,Nat.cast_one]
    ring
  have z := ReservoirLimit.ceiling pos d h s pA pB lt start finish
    (fun i hi => (smooth i hi).trans (mul_le_mul_of_nonneg_left (cost i hi) pa.le))
    (fun i hi => (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (cost i hi) (neg_nonpos.mpr pB)))
      pA.le).trans (loss i hi))
  refine z.trans_eq ?_
  simp only [s,account,Nat.cast_zero]
  ring

theorem sharper {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    q^2/(1-q^2)/(1-q^2) = ReservoirLimit.rate q 0 / (1+q^2) ∧
    q^2/(1-q^2)/(1-q^2) < ReservoirLimit.rate q 0 := by
  have a : 0 < 1-q^2 := by nlinarith
  have b : 0 < 1+q^2 := by positivity
  have eq : q^2/(1-q^2)/(1-q^2) = ReservoirLimit.rate q 0 / (1+q^2) := by
    unfold ReservoirLimit.rate ReservoirLimit.theta
    rw [sub_zero, show 1 - 2*q^2/(1+q^2) = (1-q^2)/(1+q^2) by field_simp; ring]
    field_simp
  exact ⟨eq, by rw [(div_eq_iff b.ne').mp eq.symm]; nlinarith [show 0 < q^2/(1-q^2)/(1-q^2)*q^2 by positivity]⟩

theorem finite :
    (1/4:ℝ)*(23+64)+1 ≤ 23 ∧
    (4*23+64+2+4:ℝ) ≤ 648/4 ∧
    (10+(8/15)*(64+3+1110/2^46):ℝ) < 46 := by
  norm_num

#print axioms split
#print axioms normalize
#print axioms cancel
#print axioms correction
#print axioms uniform
#print axioms slack
#print axioms pair
#print axioms limit
#print axioms sharper
#print axioms finite
end SignedReserve
