import ThieleBook.SealedMemory
open QuantumMemory Real
noncomputable section
open scoped ComplexOrder RealInnerProductSpace
namespace Tilt

theorem term {x y Z : ℝ} (g : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 0 < Z)
    (sup : y = 0 → x = 0) :
    x - y*exp (-g)/Z ≤ x*(log x-log y) + x*g + x*log Z := by
  rcases hx.eq_or_lt with e|p
  · rw [← e]
    simp [div_nonneg (mul_nonneg hy (exp_pos (-g)).le) pos.le]
  have q := lt_of_le_of_ne hy fun e => p.ne' (sup e.symm)
  have u := log_le_sub_one_of_pos (show 0 < y*exp (-g)/Z/x by positivity)
  rw [log_div (by positivity) p.ne',log_div (by positivity) pos.ne',
    log_mul q.ne' (exp_pos _).ne',log_exp] at u
  have h := mul_le_mul_of_nonneg_left u p.le
  rw [mul_sub _ _ (1:ℝ),mul_div_cancel₀ _ p.ne'] at h
  linarith

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem other (p : ProbDistribution Bool) :
    (p false : ℝ) = 1-(p true : ℝ) := by
  have h := p.2
  change (∑ i : Bool, (p i : ℝ)) = 1 at h
  simp only [Fintype.sum_bool] at h
  linarith

theorem test (P : POVM Bool A) (ρ σ : MState A) (g : ℝ) {c : ℝ}
    (finite : (qRelativeEnt ρ σ).toEReal ≤ (c : EReal)) :
    let x : ℝ := P.measure ρ true
    let y : ℝ := P.measure σ true
    (-g)*x - log (1-y+y*exp (-g)) ≤ c := by
  intro x y
  have fin : qRelativeEnt ρ σ ≠ ⊤ := by
    intro e
    rw [e] at finite
    exact EReal.coe_ne_top _ (top_unique finite)
  have h := EReal.coe_le_coe_iff.mp ((measured_binary_cost P ρ σ).trans finite)
  rw [Fintype.sum_bool,other,other] at h
  change x*(log x-log y) + (1-x)*(log (1-x)-log (1-y)) ≤ c at h
  let Z := 1-y+y*exp (-g)
  have y1 : y ≤ 1 := (P.measure σ true).2.2
  have yp : 0 ≤ y := (P.measure σ true).2.1
  have z : 0 < Z := by
    unfold Z
    rcases y1.eq_or_lt with e|l
    · rw [e]; simpa using exp_pos (-g)
    exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg yp (exp_pos _).le)
  have k (i : Bool) (a : ℝ) :=
    term a (P.measure ρ i).2.1 (P.measure σ i).2.1 z (measured_support P ρ σ fin i)
  have u := k true g
  have v := k false 0
  rw [other,other,neg_zero,exp_zero,mul_one] at v
  have e : y*exp (-g)/Z + (1-y)/Z = 1 := by
    rw [← add_div,div_eq_iff z.ne']
    unfold Z
    ring
  unfold Z x y at *
  linarith
#print axioms test
end Tilt
