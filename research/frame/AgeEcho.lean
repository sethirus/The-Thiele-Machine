import AgeChannel

/- The common completely mixed component cancels in any difference
   between two diagonal inputs. Work with whole outputs. -/
noncomputable section
open Finset AgeNoise AgeChannel
namespace AgeEcho
variable {S F R I : Type} [Fintype S] [Fintype F] [DecidableEq F] [Fintype R]
    [Fintype I]
def Law (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def gap (p v : S → ℝ) := ∑ i, |p i - v i|
def wash (q : ℝ) (I : Type) [Fintype I] := 1-(1-q)^Fintype.card I
def lower (q : ℝ) (I : Type) [Fintype I] := ((1-q)/2)^Fintype.card I

variable {q : ℝ}
theorem span (lo : 0 < q) (hi : q < 1) (I : Type) [Fintype I] :
    0 ≤ wash q I ∧ wash q I < 1 := by
  have a : 0 < 1-q := by linarith
  exact ⟨sub_nonneg.mpr (pow_le_one₀ a.le (by linarith)),sub_lt_self _ (by positivity)⟩

theorem expand (q : ℝ) (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R))
    (z : F) (p : F × R → ℝ) (y : F × R) :
    step q bits g z p y = ∑ x, p x * kernel q bits (g (z,x.2)) y := by
  unfold step noisy
  rw [← Equiv.sum_comp g (fun a => reset z p (g.symm a) * kernel q bits a y)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,reset,ite_mul,zero_mul,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true,sum_mul]
  rw [sum_comm]

variable [DecidableEq I]
theorem mass (lo : 0 < q) (hi : q < 1) (bits : F × R ≃ (I → Bool))
    (g : Equiv.Perm (F × R)) (z : F) {p : F × R → ℝ} (h : Law p) :
    Law (step q bits g z p) := by
  constructor
  · intro y
    rw [expand]
    apply sum_nonneg
    intro i _
    have a : 0 < (1-q)/2 := by linarith
    exact mul_nonneg (h.1 i) ((pow_nonneg a.le _).trans (common lo hi _ _ _))
  · simp_rw [expand]
    rw [sum_comm]
    simpa only [← mul_sum,total,mul_one] using h.2

theorem leftover (q : ℝ) (bits : S ≃ (I → Bool)) (x : S) :
    ∑ y, (kernel q bits x y - lower q I) = wash q I := by
  have c : Fintype.card S = 2^Fintype.card I := by
    simp [Fintype.card_congr bits]
  rw [sum_sub_distrib,total,sum_const,card_univ,c,nsmul_eq_mul,lower,wash,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow,show 2*((1-q)/2) = 1-q by ring]

theorem contract (lo : 0 < q) (hi : q < 1) (bits : F × R ≃ (I → Bool))
    (g : Equiv.Perm (F × R)) (z : F) {p v : F × R → ℝ} (h : Law p) (j : Law v) :
    gap (step q bits g z p) (step q bits g z v) ≤ wash q I * gap p v := by
  let K (x y : F × R) := kernel q bits (g (z,x.2)) y - lower q I
  have d (y : F × R) : step q bits g z p y - step q bits g z v y =
      ∑ x, (p x-v x)*K x y := by
    simp only [expand,K,mul_sub,sum_sub_distrib,← sum_mul,h.2,j.2,sub_mul]
    ring
  unfold gap
  simp_rw [d]
  calc
    _ ≤ ∑ y, ∑ x, |p x-v x| * K x y := by
      apply sum_le_sum
      intro y _
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl
      intro x _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ K x y from sub_nonneg.mpr (common lo hi _ _ _))]
    _ = _ := by
      rw [sum_comm,mul_comm,Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum]
      exact congrArg (fun w => |p x-v x| * w) (leftover q bits (g (z,x.2)))

#print axioms span
#print axioms expand
#print axioms mass
#print axioms leftover
#print axioms contract
end AgeEcho
