import WireBend

/- Count by losing votes. The weights are scaled by 2^n to avoid
   rounding any tail or point mass. -/
noncomputable section
open Real Finset
namespace CollectiveLayer

def weight (n : ℕ) (r : ℝ) (i : ℕ) :=
  (n.choose i : ℝ) * (1-r)^i * (1+r)^(n-i)

variable {n h i : ℕ} {r : ℝ}

lemma adjacent (hi : i < n) :
    weight n r (i+1) * ((i+1:ℝ)*(1+r)) =
      weight n r i * ((n-i:ℝ)*(1-r)) := by
  have ch : (n.choose (i+1):ℝ) * (i+1:ℝ) = n.choose i * ((n:ℝ)-i) := by
    have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n i)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] using e
  unfold weight
  rw [show (1+r)^(n-i) = (1+r)^(n-(i+1)) * (1+r) by
    rw [← pow_succ, show n-(i+1)+1=n-i by omega],pow_succ]
  linear_combination (1-r)^i * (1-r) * (1+r)^(n-(i+1)) * (1+r) * ch

theorem mode (hh : h ≤ n) (lo : 0 ≤ r) (hi : r < 1)
    (center : n*r = n-2*h) (j : ℕ) (hj : j ≤ n) :
    weight n r j ≤ weight n r h := by
  have nonneg (i : ℕ) : 0 ≤ weight n r i := by
    have := sub_pos.mpr hi
    unfold weight
    positivity
  rcases le_total j h with jl|jl
  · clear hj
    induction jl using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i lt ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*(1+r) by positivity)
      rw [adjacent (lt.trans_le hh)]
      have e : (i:ℝ)+1 ≤ h := by exact_mod_cast lt
      apply mul_le_mul_of_nonneg_left _ (nonneg i)
      linarith
  induction j, jl using Nat.le_induction with
  | base => exact le_rfl
  | succ i le ih =>
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*(1+r) by positivity)
    rw [adjacent hj]
    have e : (h:ℝ) ≤ i := by exact_mod_cast le
    apply mul_le_mul_of_nonneg_left _ (nonneg i)
    linarith

theorem layer (hh : h ≤ n) (lo : 0 ≤ r) (hi : r < 1)
    (center : n*r = n-2*h) :
    (2:ℝ)^n ≤ (n+1:ℝ) * weight n r h := by
  calc
    _ = ∑ i ∈ range (n+1), weight n r i := by
      rw [show (2:ℝ) = (1-r)+(1+r) by ring, add_pow]
      apply sum_congr rfl
      intro i _
      unfold weight
      ring
    _ ≤ ∑ _i ∈ range (n+1), weight n r h := by
      exact sum_le_sum fun i h' => mode hh lo hi center i (Nat.le_of_lt_succ (mem_range.mp h'))
    _ = _ := by simp

theorem entropy (hh : h ≤ n) (lo : 0 ≤ r) (hi : r < 1)
    (center : n*r = n-2*h) :
    (2:ℝ)^n ≤ (n+1:ℝ) * n.choose h * exp (n*(r^2/2+r^4)) := by
  have p : 0 < 1-r := by linarith
  have t : 0 < 1+r := by linarith
  have b := WireBend.binary lo hi.le
  have g : 1-√(1-r^2) ≤ r^2/2+r^4 := by
    have v : 0 ≤ 1-r^2 := by nlinarith
    let x := 1-√(1-r^2)
    have hx : x^2 = 2*x-r^2 := by unfold x; nlinarith [sq_sqrt v]
    have l : 0 ≤ x := by unfold x; nlinarith [sq_sqrt v]
    have u : x ≤ r^2 := by unfold x; nlinarith [sq_sqrt v, sqrt_nonneg (1-r^2)]
    change x ≤ _
    nlinarith [pow_le_pow_left₀ l u 2]
  have bd : (1-r)^h * (1+r)^(n-h) ≤ exp (n*(r^2/2+r^4)) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hh]
    apply le_trans _ (mul_le_mul_of_nonneg_left (b.trans g) (Nat.cast_nonneg _))
    apply le_of_eq
    linear_combination (log (1-r)-log (1+r))/2 * center
  apply le_trans (layer hh lo hi center)
  unfold weight
  rw [← mul_assoc,← mul_assoc, mul_assoc ((n+1:ℝ) * n.choose h)]
  exact mul_le_mul_of_nonneg_left bd (by positivity)

end CollectiveLayer
#print axioms CollectiveLayer.mode
#print axioms CollectiveLayer.layer
#print axioms CollectiveLayer.entropy
