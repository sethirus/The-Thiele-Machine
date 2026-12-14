import Series

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open HermitianMat Reflect Series
namespace Fixed
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem twice (m : Mirror A) (x : MState A) :
    (2:ℝ) • (step fair m x).M = x.M + x.M.conj m.U := by
  have a : action fair m x (step fair m x) := Classical.choose_spec (exists_output m fair x)
  apply HermitianMat.ext
  rw [mat_smul, mat_add, conj_apply_mat, MState.mat_M, MState.mat_M, m.h.eq,a]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,fair,smul_eq_mul]
  push_cast
  ring

theorem double (m : Mirror A) (x : HermitianMat A ℂ) :
    (2:ℝ) • x.conj m.U = ((2:ℝ) • x).conj m.U := by
  rw [two_smul,two_smul,map_add]

theorem fixed (m : Mirror A) (x : MState A) :
    (step fair m x).M.conj m.U = (step fair m x).M := by
  apply (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0))
  dsimp only
  rw [double,twice,map_add,conj_conj,m.sq,conj_one,add_comm]

theorem log_fixed (m : Mirror A) (z : MState A) (h : z.M.conj m.U = z.M) :
    z.M.log.conj m.U = z.M.log := by
  let u : Matrix.unitaryGroup A ℂ := ⟨m.U,by
    constructor <;> change _ = 1 <;> simp [Matrix.star_eq_conjTranspose,m.h.eq,m.sq]⟩
  have e := log_conj_unitary z.M u
  change (z.M.conj m.U).log = z.M.log.conj m.U at e
  rwa [h,eq_comm] at e

theorem pair (m : Mirror A) (x z : MState A) (h : z.M.conj m.U = z.M) :
    ⟪(step fair m x).M,z.M.log⟫ = ⟪x.M,z.M.log⟫ := by
  have a : ⟪x.M.conj m.U,z.M.log⟫ = ⟪x.M,z.M.log.conj m.U⟫ := by
    rw [inner_eq_re_trace,inner_eq_re_trace,conj_apply_mat,conj_apply_mat,m.h.eq]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm m.U,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [log_fixed m z h] at a
  have b := congrArg (fun t => ⟪t,z.M.log⟫) (twice m x)
  dsimp only at b
  rw [real_inner_smul_left,inner_add_left,a] at b
  linarith

theorem support (x : MState A) (l : List (Mirror A)) :
    (run fair x l).M.ker ≤ x.M.ker := by
  induction l with
  | nil => exact le_refl _
  | cons m l ih =>
    apply le_trans _ ih
    apply ker_le_of_le_smul (by norm_num : (2:ℝ) ≠ 0) (run fair x l).nonneg
    change _ ≤ (2:ℝ) • (step fair m (run fair x l)).M
    rw [twice]
    exact le_add_of_nonneg_right (conj_nonneg _ (run fair x l).nonneg)
#print axioms pair
#print axioms support
end Fixed
