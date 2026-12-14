import OldRate

noncomputable section
open AgeRate OldRate Real
namespace OldWidth
variable {q ε : ℝ}

theorem decay (lo : 0 < q) (hi : q < 1) (m n : ℕ) :
    (1-2*tail q m)^n ≤ exp (-2*n*tail q m) := by
  have h := half lo hi m
  have j : 1-2*tail q m ≤ exp (-2*tail q m) := by
    linarith [add_one_le_exp (-2*tail q m)]
  rw [show -2*n*tail q m = (n:ℝ)*(-2*tail q m) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) j _

theorem bound (lo : 0 < q) (hi : q < 1) (pos : 0 < ε) (k m n : ℕ)
    (room : 2*m+1+2 ≤ k) (sep : ε < (1-2*tail q m)^n) :
    (n:ℝ) < (-log ε / (2*pref q)) * k * exp (k*alpha q) := by
  have t := (Real.log_lt_iff_lt_exp pos).mpr (sep.trans_le (decay lo hi m n))
  have h : 2*n*tail q m < -log ε := by linarith
  let r := 2*m+1
  have p : 0 < pref q := div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  have u : (r:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show r+1 ≤ k by unfold r; omega)
  have b : 0 < tail q m := by
    have hh : 0 < ((r:ℝ)+1)*tail q m := lt_of_lt_of_le
      (mul_pos p (exp_pos _)) (middle lo hi m)
    exact pos_of_mul_pos_right hh (by positivity)
  have s : pref q * exp (-(k * alpha q)) ≤ k * tail q m := by
    calc
      _ ≤ pref q * exp (-(r * alpha q)) := by
        apply mul_le_mul_of_nonneg_left _ p.le
        apply exp_le_exp.mpr
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (positive lo hi).le)
      _ ≤ ((r:ℝ)+1)*tail q m := middle lo hi m
      _ ≤ _ := mul_le_mul_of_nonneg_right u b.le
  have d : (n:ℝ)*2*(pref q*exp (-(k*alpha q))) < -log ε*k := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left s (by positivity)) ?_
    have hk : 0 < (k:ℝ) := by linarith
    convert mul_lt_mul_of_pos_right h hk using 1
    ring
  rw [exp_neg] at d
  field_simp at d ⊢
  linarith

theorem absorb {a z C : ℝ} (ha : 0 < a) (hz : a < z) :
    ∃ K : ℕ, ∀ k ≥ K, C * (k:ℝ) * exp (k*a) + 3 < exp (k*z) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(C+3)/(z-a)^2)
  refine ⟨K+1,fun k hk => ?_⟩
  have p : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have l : 2*(C+3) < (k:ℝ)*(z-a)^2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr hz))).mp
    exact hK.trans_le (Nat.cast_le.mpr (by omega))
  have t := Real.quadratic_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hz.le))
  have h : C*k+3 < exp (k*(z-a)) := by
    have v := mul_lt_mul_of_pos_left l (show 0 < (k:ℝ) by linarith)
    nlinarith [mul_pos (show 0 < (k:ℝ) by linarith) (sub_pos.mpr hz)]
  have e := Real.one_le_exp_iff.mpr (show 0 ≤ k*a by positivity)
  conv_rhs => rw [show (k:ℝ)*z=k*(z-a)+k*a by ring,exp_add]
  nlinarith [mul_lt_mul_of_pos_right h (exp_pos (k*a))]

theorem ceiling (lo : 0 < q) (hi : q < 1) (pos : 0 < ε)
    {z : ℝ} (larger : alpha q < z) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m n : ℕ, 2*m+1+2 ≤ k →
      ε < (1-2*tail q m)^n → log ((n:ℝ)+3) < k*z := by
  obtain ⟨K,h⟩ := absorb (C := -log ε / (2*pref q)) (positive lo hi) larger
  exact ⟨K,fun k hk m n a s => (log_lt_iff_lt_exp (by positivity)).mpr
    ((add_lt_add_left (bound lo hi pos k m n a s) 3).trans (h k hk))⟩

#print axioms decay
#print axioms bound
#print axioms absorb
#print axioms ceiling
end OldWidth
