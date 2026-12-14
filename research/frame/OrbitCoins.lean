import Tilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/- Entropy estimates for the four-cell coupling in the orbit argument.
   The convention x log x = 0 at zero is used throughout. -/
noncomputable section
open Real
namespace PairLaw

def term (x y : ℝ) := x*(log x-log y)
def bias (a : ℝ) := term (1/2+a) (1/2) + term (1/2-a) (1/2)

theorem quadratic {a : ℝ} (h : |a| ≤ 1/2) : 2*a^2 ≤ bias a := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  have t := Tilt.term (x := 1/2+a) (y := 1/2) (-(2*a))
    (by linarith) (by norm_num) (cosh_pos (2*a)) (by norm_num)
  have u := Tilt.term (x := 1/2-a) (y := 1/2) (2*a)
    (by linarith) (by norm_num) (cosh_pos (2*a)) (by norm_num)
  have e : 1/2*exp (- -(2*a))/cosh (2*a)+1/2*exp (-(2*a))/cosh (2*a) = 1 := by
    rw [neg_neg,← add_div,div_eq_iff (cosh_pos _).ne',cosh_eq]
    ring
  have low := log_le_log (cosh_pos (2*a)) (cosh_le_exp_half_sq (2*a))
  rw [log_exp] at low
  unfold bias term
  linarith

theorem small {x y p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : p/2 ≤ y) :
    term x y ≤ x-y + 2/p*(x-y)^2 := by
  have yp : 0 < y := by linarith
  have g : term x y ≤ x-y+(x-y)^2/y := by
    rcases hx.eq_or_lt with e|g
    · rw [← e]
      unfold term
      field_simp
      linarith
    have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos g yp)) hx
    rw [log_div g.ne' yp.ne'] at a
    refine le_trans a (le_of_eq ?_)
    field_simp
    ring
  refine g.trans (add_le_add_right ?_ _)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ yp).mpr
    (by rw [div_mul_eq_mul_div,le_div_iff₀ hp]; linarith)) (sq_nonneg _)

theorem large {x y p : ℝ} (hx : 0 ≤ x) (hi : x ≤ 1)
    (hp : 0 < p) (hy : p/2 ≤ y) :
    term x y ≤ x*log (2/p) := by
  apply mul_le_mul_of_nonneg_left _ hx
  have a := log_nonpos hx hi
  have b := log_le_log (by positivity : 0 < p/2) hy
  rw [log_div (by norm_num) hp.ne']
  rw [log_div hp.ne' (by norm_num)] at b
  linarith
#print axioms quadratic
#print axioms small
#print axioms large
end PairLaw
end

noncomputable section
open PairLaw Real
namespace Cells

def bit (a : ℝ) (i : Bool) := if i then 1/2+a else 1/2-a
def coin (p : ℝ) (i j : Bool) := if i=j then (1-p)/2 else p/2
def adjust (p a b : ℝ) (i j : Bool) :=
  coin p i j + ((if i then a else -a)+(if j then b else -b))/2
def joint (p a b : ℝ) (i j : Bool) :=
  if |a|+|b| ≤ p then adjust p a b i j else bit a i * bit b j

def price (p : ℝ) := log (2/p)/p^2

theorem rows (p a b : ℝ) (i : Bool) : ∑ j, joint p a b i j = bit a i := by
  cases i <;> by_cases h : |a|+|b| ≤ p <;>
    simp [joint,h,adjust,coin,bit] <;> ring

theorem cols (p a b : ℝ) (j : Bool) : ∑ i, joint p a b i j = bit b j := by
  cases j <;> by_cases h : |a|+|b| ≤ p <;>
    simp [joint,h,adjust,coin,bit] <;> ring

variable {a b p : ℝ}

theorem floor (half : p ≤ 1/2) (i j : Bool) : p/2 ≤ coin p i j := by
  unfold coin
  split <;> linarith

theorem valid (half : p ≤ 1/2) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (i j : Bool) :
    0 ≤ joint p a b i j := by
  unfold joint
  have a' := abs_le.mp ha
  have b' := abs_le.mp hb
  split
  · unfold adjust
    have e := floor half i j
    split <;> split <;> linarith [le_abs_self a,le_abs_self b,neg_le_abs a,neg_le_abs b]
  · apply mul_nonneg <;> unfold bit <;> split <;> linarith

theorem sizes (hp : 0 < p) (half : p ≤ 1/2) : 1/p ≤ price p := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < p/2)
  rw [log_div hp.ne' (by norm_num)] at h
  unfold price
  rw [log_div (by norm_num) hp.ne',div_le_div_iff₀ hp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show p ≤ log 2-log p by linarith) hp.le]

theorem couple (hp : 0 < p) (half : p ≤ 1/2) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    (∑ i, ∑ j, term (joint p a b i j) (coin p i j)) ≤ price p*(bias a + bias b) := by
  have low := add_le_add (quadratic ha) (quadratic hb)
  have h := sizes hp half
  have pos := lt_of_lt_of_le (by positivity : 0 < 1/p) h
  by_cases near : |a|+|b| ≤ p
  · have one (i j : Bool) := small (valid half ha hb i j) hp (floor half i j)
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low pos.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*a^2+2*b^2))
    simp [joint,near,adjust]
    apply le_of_eq
    ring
  · have top (i j : Bool) : joint p a b i j ≤ 1 := by
      have x := valid half ha hb i (!j)
      have z := rows p a b i
      rw [Fintype.sum_bool] at z
      have t : bit a i ≤ 1 := by unfold bit;split <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
      cases j <;> simp only [Bool.not_true, Bool.not_false] at x <;> linarith
    have one (i j : Bool) := large (valid half ha hb i j) (top i j) hp (floor half i j)
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j) ?_
    simp_rw [← Finset.sum_mul,rows]
    have one' : ∑ i, bit a i = 1 := by simp [bit];ring
    have sq := pow_le_pow_left₀ hp.le (not_le.mp near).le 2
    have d : p^2 ≤ bias a+bias b := by
      nlinarith [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
    rw [one',one_mul]
    exact le_trans (le_of_eq (div_mul_cancel₀ (log (2/p)) (by positivity : p^2 ≠ 0)).symm)
      (mul_le_mul_of_nonneg_left d pos.le)
#print axioms rows
#print axioms cols
#print axioms valid
#print axioms couple
end Cells
end

noncomputable section
open Real PairLaw Finset
namespace Prefix

theorem factor {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v) :
    term (x*y) (u*v) = y*term x u+x*term y v := by
  rcases hx.eq_or_lt with e|a
  · simp [← e,term]
  rcases hy.eq_or_lt with e|b
  · simp [← e,term]
  unfold term
  rw [log_mul a.ne' b.ne',log_mul hu.ne' hv.ne']
  ring

def mass (P : Bool → ℝ) := P true + P false
def prob (P : Bool → ℝ) (i : Bool) :=
  if mass P = 0 then 1/2 else P i / mass P

variable {P : Bool → ℝ}

theorem pos (h : ∀ i, 0 ≤ P i) : 0 ≤ mass P := add_nonneg (h _) (h _)

theorem next_pos (h : ∀ i, 0 ≤ P i) (i : Bool) : 0 ≤ prob P i := by
  unfold prob
  split
  · norm_num
  exact div_nonneg (h i) (pos h)

theorem total (P : Bool → ℝ) : prob P true + prob P false = 1 := by
  unfold prob
  split
  · norm_num
  · rw [← add_div]
    exact div_self (by assumption : mass P ≠ 0)

theorem law (h : ∀ i, 0 ≤ P i) (i : Bool) : mass P * prob P i = P i := by
  unfold prob
  split
  · rename_i z
    rw [z,zero_mul]
    unfold mass at z
    cases i <;> linarith [h true,h false]
  · exact mul_div_cancel₀ _ (by assumption)

def offset (P : Bool → ℝ) := prob P true - 1/2

theorem range_half (h : ∀ i, 0 ≤ P i) : |offset P| ≤ 1/2 := by
  unfold offset
  rw [abs_le]
  constructor <;> linarith [total P,next_pos h true,next_pos h false]

theorem price {u : ℝ} (hu : 0 < u) (h : ∀ i, 0 ≤ P i) :
    ∑ i, term (P i) (u*(1/2)) =
    term (mass P) u + mass P * bias (offset P) := by
  have g (i : Bool) := factor (pos h) (next_pos h i) hu (by norm_num : (0:ℝ)<1/2)
  simp_rw [law h] at g
  have r : 1/2 + offset P = prob P true := by unfold offset;ring
  have s : 1/2 - offset P = prob P false := by unfold offset;linarith [total P]
  rw [Fintype.sum_bool,g,g,bias,r,s]
  linear_combination term (mass P) u * total P
#print axioms factor
#print axioms law
#print axioms range_half
#print axioms price
end Prefix
end

/- Extend a joint law by one bit on each side, using only that
   side's own history to determine the next marginal. -/
noncomputable section
open Real PairLaw Prefix Finset
namespace Leaf

variable {P B : Bool → ℝ} {p w u : ℝ}

theorem recover (P : Bool → ℝ) (i : Bool) :
    Cells.bit (offset P) i = prob P i := by
  cases i <;> simp [Cells.bit,offset]
  linarith [total P]

def grow (p w : ℝ) (P B : Bool → ℝ) (i j : Bool) :=
  w * Cells.joint p (offset P) (offset B) i j

theorem rows (i : Bool) : (∑ j, grow p w P B i j) = w * prob P i := by
  unfold grow
  rw [← mul_sum,Cells.rows,recover]

theorem cols (j : Bool) : (∑ i, grow p w P B i j) = w * prob B j := by
  unfold grow
  rw [← mul_sum,Cells.cols,recover]

theorem valid (half : p ≤ 1/2) (hw : 0 ≤ w) (hP : ∀ i, 0 ≤ P i) (hB : ∀ i, 0 ≤ B i)
    (i j : Bool) : 0 ≤ grow p w P B i j :=
  mul_nonneg hw (Cells.valid half (range_half hP) (range_half hB) _ _)

theorem bound (hp : 0 < p) (half : p ≤ 1/2) (hw : 0 ≤ w) (hu : 0 < u)
    (hP : ∀ i, 0 ≤ P i) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, ∑ j, term (grow p w P B i j) (u*Cells.coin p i j)) ≤
      term w u + Cells.price p * (w*bias (offset P) + w*bias (offset B)) := by
  have e (i j : Bool) := factor hw (Cells.valid half (range_half hP) (range_half hB) i j)
    hu (lt_of_lt_of_le (by positivity : 0 < p/2) (Cells.floor half i j))
  have one : (∑ i, ∑ j, Cells.joint p (offset P) (offset B) i j) = 1 := by
    simp_rw [Cells.rows,recover]
    rw [Fintype.sum_bool,total]
  unfold grow
  simp_rw [e,sum_add_distrib,← sum_mul,← mul_sum]
  rw [one,one_mul]
  apply add_le_add_right
  refine le_trans (mul_le_mul_of_nonneg_left
    (Cells.couple hp half (range_half hP) (range_half hB)) hw) ?_
  exact le_of_eq (by ring)
#print axioms rows
#print axioms cols
#print axioms valid
#print axioms bound
end Leaf
end
