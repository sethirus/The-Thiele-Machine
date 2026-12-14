import AgeRate
import Mathlib.Data.Nat.Choose.Sum

/- A matching ceiling for the one-row construction. Keep the whole
   middle layer of the binomial experiment, even at odd row length. -/
noncomputable section
open Finset AgeRate AgeRisk Real
namespace OldRate

variable {q : ℝ}

def atom (q : ℝ) (r i : ℕ) :=
  prob q true ^ i * prob q false ^ (r-i) * (r.choose i : ℝ)

def tail (q : ℝ) (m : ℕ) :=
  ∑ i ∈ range (m+1), atom q (2*m+1) (2*m+1-i)

theorem normalized (q : ℝ) (r : ℕ) :
    ∑ i ∈ range (r+1), atom q r i = 1 := by
  unfold atom
  rw [← add_pow,show prob q true + prob q false = 1 by simp [prob]; ring,one_pow]

theorem half (lo : 0 < q) (hi : q < 1) (m : ℕ) :
    2*tail q m < 1 := by
  let r := 2*m+1
  have pair (i : ℕ) (h : i ∈ range (m+1)) : atom q r (r-i) < atom q r i := by
    have a := mem_range.mp h
    have d : i < r-i := by unfold r; omega
    have t := prob_pos lo hi true
    have u := prob_pos lo hi false
    have p : prob q true < prob q false := by simp [prob]; linarith
    unfold atom
    rw [Nat.sub_sub_self (by omega : i ≤ r),Nat.choose_symm (by omega : i ≤ r)]
    apply mul_lt_mul_of_pos_right _ (by exact_mod_cast Nat.choose_pos (by omega : i ≤ r))
    let k := r-i-i
    have hk : 0 < k := by unfold k; omega
    have v := pow_lt_pow_left₀ p t.le (Nat.ne_of_gt hk)
    rw [show r-i = i+k by unfold k; omega, pow_add,pow_add]
    nlinarith [mul_lt_mul_of_pos_left v (mul_pos (pow_pos t i) (pow_pos u i))]
  have s := normalized q r
  rw [show r+1=m+1+(m+1) by unfold r; omega,sum_range_add] at s
  have e : tail q m = ∑ i ∈ range (m+1), atom q r (m+1+i) := by
    rw [← sum_range_reflect (fun i => atom q r (m+1+i)) (m+1)]
    apply sum_congr rfl
    intro i h
    exact congrArg (atom q r) (by have := mem_range.mp h; omega)
  have h : tail q m < ∑ i ∈ range (m+1), atom q r i :=
    sum_lt_sum_of_nonempty (by simp) pair
  linarith

theorem centre (m : ℕ) :
    (2:ℝ)^(2*m+1) ≤ (↑(2*m+1)+1 : ℝ) * ((2*m+1).choose (m+1) : ℝ) := by
  let r := 2*m+1
  have p : 2^r ≤ (r+1)*r.choose (m+1) := by
    calc
      _ = ∑ i ∈ range (r+1), r.choose i := (Nat.sum_range_choose r).symm
      _ ≤ ∑ _ ∈ range (r+1), r.choose (r/2) := sum_le_sum fun i _ => Nat.choose_le_middle i r
      _ = _ := by simp [show r/2=m by unfold r; omega,r,Nat.choose_symm_half]
  exact_mod_cast p

def pref (q : ℝ) := (1-q)/root q

theorem middle (lo : 0 < q) (hi : q < 1) (m : ℕ) :
    pref q * exp (-((↑(2*m+1) : ℝ)*alpha q)) ≤
      ((↑(2*m+1) : ℝ)+1)*tail q m := by
  let r := 2*m+1
  have h : atom q r (m+1) ≤ tail q m := by
    have t := prob_pos lo hi true
    have u := prob_pos lo hi false
    have p : atom q r (r-m) ≤ tail q m :=
      single_le_sum (f := fun i => atom q r (r-i))
        (fun i _ => by unfold atom; positivity) (show m ∈ range (m+1) by simp)
    rwa [show r-m=m+1 by unfold r; omega] at p
  have z : 0 < root q := sqrt_pos.mpr (by nlinarith)
  have id : pref q * (root q)^r =
      2^r * (prob q true^(m+1)*prob q false^m) := by
    rw [show r=2*m+1 by rfl,pow_succ,pow_mul,show root q^2=1-q^2 from sq_sqrt (by nlinarith)]
    rw [pow_succ (2:ℝ),pow_mul,pow_succ (prob q true) m]
    unfold pref
    simp only [prob, if_true, Bool.false_eq_true, if_false]
    rw [show 1-q^2=2^2*((1-q)/2)*((1+q)/2) by ring,mul_pow,mul_pow]
    field_simp
  rw [← power lo hi,id]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (r:ℝ)+1))
  unfold atom
  rw [show r-(m+1)=m by unfold r; omega]
  have t := prob_pos lo hi true
  have u := prob_pos lo hi false
  exact (mul_le_mul_of_nonneg_right (centre m) (by positivity :
    0 ≤ prob q true^(m+1)*prob q false^m)).trans_eq (by unfold r; ring)

#print axioms normalized
#print axioms half
#print axioms centre
#print axioms middle
end OldRate
