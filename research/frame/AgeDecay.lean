import AgeOff

/- Compare a matrix with its diagonal companion. Absolute values are
   summed entry by entry here, not over singular values. -/
noncomputable section
open Finset Matrix AgeNoise AgeChannel AgeOff
namespace AgeDecay
variable {S I : Type} [Fintype S] [Fintype I]
def mass (M : Matrix S S ℂ) := ∑ i, ∑ j, ‖M i j‖
def hollow (M : Matrix S S ℂ) := ∀ i, M i i = 0

theorem nonneg (M : Matrix S S ℂ) : 0 ≤ mass M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem one (M : Matrix S S ℂ) (x y : S) : ‖M x y‖ ≤ mass M :=
  (single_le_sum (f := fun i => ‖M x i‖) (fun _ _ => norm_nonneg _) (mem_univ y)).trans
    (single_le_sum (f := fun i => ∑ j, ‖M i j‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ x))

theorem no_diagonal (q : ℝ) (bits : S ≃ (I → Bool)) {M : Matrix S S ℂ}
    (h : hollow M) : hollow (layer q bits M) := by
  intro x
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  change M a b * coeff q bits a b x x = 0
  by_cases e : a = b
  · subst b; rw [h, zero_mul]
  · rw [diag_zero q bits e,mul_zero]

theorem decay [DecidableEq I] {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (bits : S ≃ (I → Bool)) {M : Matrix S S ℂ} (h : hollow M) :
    mass (layer q bits M) ≤ q * mass M := by
  let w (x y a b : S) := ‖M a b‖ * ‖coeff q bits a b x y‖
  have e (x y : S) : ‖layer q bits M x y‖ ≤ ∑ a, ∑ b, w x y a b := by
    unfold layer
    rw [of_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro a _
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul,w,coeff]
  have f (a b : S) : ∑ x, ∑ y, w x y a b ≤ q * ‖M a b‖ := by
    by_cases d : a = b
    · subst b; simp [w,h a]
    · unfold w
      simp only [← mul_sum]
      rw [mul_comm q]
      exact mul_le_mul_of_nonneg_left (bound lo hi bits d) (norm_nonneg _)
  calc
    _ ≤ ∑ x, ∑ y, ∑ a, ∑ b, w x y a b :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => e x y
    _ = ∑ a, ∑ b, ∑ x, ∑ y, w x y a b := by
      have g (x : S) : ∑ y, ∑ a, ∑ b, w x y a b = ∑ a, ∑ b, ∑ y, w x y a b := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      simp_rw [g]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      simp only [mass,mul_sum]
      exact sum_le_sum fun a _ => sum_le_sum fun b _ => f a b

theorem reindex [DecidableEq S] (g : Equiv.Perm S) (M : Matrix S S ℂ) :
    mass (unit g * M * (unit g)ᴴ) = mass M := by
  have u (x : S) : ∑ y, ‖M x (g.symm y)‖ = ∑ y, ‖M x y‖ :=
    Equiv.sum_comp g.symm (fun y => ‖M x y‖)
  simp only [mass,permute,u]
  exact Equiv.sum_comp g.symm (fun x => ∑ y, ‖M x y‖)

variable {F R : Type} [Fintype F] [DecidableEq F] [Fintype R]
theorem discard (z : F) (M : Box F R) : mass (install z M) ≤ mass M := by
  have j (a : F) (x : R) : ∑ b, ∑ y, ‖install z M (a,x) (b,y)‖ =
      if a=z then ∑ y, ‖∑ b : F, M (b,x) (b,y)‖ else 0 := by
    by_cases e : a = z
    · simp [install,e,apply_ite norm,sum_ite_irrel]
    · simp [install,e]
  simp only [mass,Fintype.sum_prod_type,j,sum_ite_irrel,sum_const_zero,sum_ite_eq',
    mem_univ,if_true]
  rw [sum_comm (f := fun b x => ∑ c, ∑ y, ‖M (b,x) (c,y)‖)]
  apply sum_le_sum
  intro x _
  refine (sum_le_sum (fun y _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun b _ => single_le_sum (f := fun c => ∑ y, ‖M (b,x) (c,y)‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ b)

variable [DecidableEq R]
theorem tick_bound [DecidableEq I] {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R)) (z : F)
    {M : Box F R} (h : hollow M) :
    hollow (tick q bits g z M) ∧ mass (tick q bits g z M) ≤ q * mass M := by
  have e : hollow (unit g * install z M * (unit g)ᴴ) := by
    intro i
    rw [permute]
    simp [install, show ∀ a, M a a = 0 from h]
  exact ⟨no_diagonal q bits e,(decay lo hi bits e).trans
    (mul_le_mul_of_nonneg_left ((reindex g _).trans_le (discard z M)) lo.le)⟩

#print axioms no_diagonal
#print axioms decay
#print axioms reindex
#print axioms discard
#print axioms tick_bound
end AgeDecay
