import AgeShift

/- Every vote sees different birth times. Two votes can share almost
   the whole board. The sum bound does not need independent votes. -/
noncomputable section
open AgeRisk AgeFlips AgeShift Finset Real
namespace AgeVotes
variable {q : ℝ} {r d L : ℕ}

def law (q : ℝ) (w : Tape r d L) := ∏ t, weight q (w t)

theorem normalized (q : ℝ) (r d L : ℕ) : ∑ w : Tape r d L, law q w = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : Fin (d+1+L) => Life r (d+1))
    (fun _ => weight q)]
  simp [life_mass]

theorem births (i : ℕ) (hi : i ≤ L) (d : ℕ) :
    Function.Injective (born d L (d+1+i)) := by
  intro j k h
  have e := congrArg Fin.val h
  simp only [born,Nat.mod_eq_of_lt (show d+1+i-1-j.val < d+1+L by omega),
    Nat.mod_eq_of_lt (show d+1+i-1-k.val < d+1+L by omega)] at e
  apply Fin.ext
  omega

def rate (q : ℝ) (d : ℕ) := ∑ j : Fin (d+1), AgeRate.alpha (q^(j.val+1))

theorem mean_cost (lo : 0 < q) (hi : q < 1) (r d i : ℕ) (h : i ≤ L) (b : Bool) :
    ∑ w : Tape r d L, law q w * costs q (paper w b (d+1+i)) b =
      exp (-(r * rate q d)) := by
  unfold law paper costs batch
  rw [AgeFlips.separate (weight q) (life_mass q r (d+1)) _
    (births i h d) (fun j w => price (q^(j.val+1)) (aged w (j.val+1) b) b)]
  rw [rate, mul_sum, ← sum_neg_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro j _
  rw [cost lo hi _ j.isLt r b,AgeRate.power (by positivity) (less lo hi j.val)]

theorem positive (lo : 0 < q) (hi : q < 1) (x : Board r d) (b : Bool) :
    0 < costs q x b := prod_pos fun i _ =>
      AgeRisk.positive (by positivity) (less lo hi i.val) _ _

theorem wrong (lo : 0 < q) (hi : q < 1) (x : Board r d) (b : Bool)
    (bad : vote q x ≠ b) : 1 ≤ costs q x b := by
  refine AgeRead.wrong _ (positive lo hi x) ?_ b bad
  unfold costs
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => inverse (by positivity) (less lo hi j.val) _

def endRead (q : ℝ) (u : ℕ → Board r d) (x : Board r d) (b : Bool) (w : Tape r d L) :=
  vote q (run u q w b x (d+1+L))
def risk (q : ℝ) (u : ℕ → Board r d) (x : Board r d) (b : Bool) (L : ℕ) :=
  ∑ w : Tape r d L, law q w * (if endRead q u x b w = b then (0:ℝ) else 1)
def yes (q : ℝ) (u : ℕ → Board r d) (x : Board r d) (b : Bool) (L : ℕ) :=
  ∑ w : Tape r d L, law q w * (if endRead q u x b w = true then (1:ℝ) else 0)

theorem bound (lo : 0 < q) (hi : q < 1) (u : ℕ → Board r d) (x : Board r d)
    (b : Bool) (L : ℕ) :
    risk q u x b L ≤ ((L:ℝ)+1) * exp (-(r * rate q d)) := by
  let charge (w : Tape r d L) (i : ℕ) := costs q (paper w b (d+1+i)) b
  have path (w : Tape r d L) :
      (if endRead q u x b w = b then (0:ℝ) else 1) ≤ ∑ i ∈ range (L+1), charge w i := by
    have nn (j : ℕ) (_ : j ∈ range (L+1)) : 0 ≤ charge w j :=
      (positive lo hi _ _).le
    split
    · exact sum_nonneg nn
    next bad =>
      obtain ⟨j,hj,h⟩ := first_bad q u w b x bad
      exact (wrong lo hi _ _ h).trans (single_le_sum nn hj)
  have nonneg (w : Tape r d L) : 0 ≤ law q w := by
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
      prod_nonneg fun _ _ => (prob_pos lo hi _).le
  unfold risk
  refine (sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (path w) (nonneg w))).trans_eq ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  have e := sum_congr (s₁ := range (L+1)) rfl (fun i hi' =>
    mean_cost lo hi r d i (show i ≤ L from Nat.le_of_lt_succ (mem_range.mp hi')) b)
  unfold charge
  rw [e]
  simp

theorem distance (lo : 0 < q) (hi : q < 1) (u v : ℕ → Board r d)
    (x y : Board r d) (L : ℕ) :
    1 - 2*((L:ℝ)+1) * exp (-(r * rate q d)) ≤
      yes q u x true L - yes q v y false L := by
  have a : yes q u x true L + risk q u x true L = 1 := by
    unfold yes risk
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (normalized q r d L)
    apply sum_congr rfl
    intro w _
    cases endRead q u x true w <;> simp
  have b : yes q v y false L = risk q v y false L := by
    apply sum_congr rfl
    intro w _
    cases endRead q v y false w <;> simp
  linarith [bound lo hi u x true L, bound lo hi v y false L]

#print axioms normalized
#print axioms births
#print axioms mean_cost
#print axioms wrong
#print axioms bound
#print axioms distance
end AgeVotes
