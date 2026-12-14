import AgeState
import Mathlib.Algebra.Order.Chebyshev

/- The concentration charge for replacing any part of the memory.
   X can be a scaled state or a signed difference. No product
   assumption on the discarded and retained wires is needed. -/
noncomputable section
open Finset Matrix AgeState
open scoped MatrixOrder ComplexOrder
namespace PortPower

variable {S F R : Type} [Fintype S] [Fintype F] [Fintype R]

def power (X : Matrix S S ℂ) := ∑ j, ∑ i, ‖X i j‖ ^ 2

theorem positive (X : Matrix S S ℂ) : 0 ≤ power X := by
  unfold power
  positivity

theorem trace_power (X : Matrix S S ℂ) : (power X : ℂ) = (Xᴴ * X).trace := by
  classical
  rw [power,Complex.ofReal_sum,trace]
  exact sum_congr rfl fun i _ => (AgeState.column X i).symm

theorem rotate [DecidableEq S] (U X : Matrix S S ℂ) (h : Uᴴ * U = 1) :
    power (U * X * Uᴴ) = power X := by
  apply Complex.ofReal_injective
  rw [trace_power,trace_power,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,h,Matrix.one_mul]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc,h,Matrix.mul_one]

theorem purity [DecidableEq S] {D : Matrix S S ℂ} (h : density D) : power D ≤ 1 := by
  have total := (entries h).1.2
  have a : power D ≤ ∑ j, ∑ i, diagLaw D i * diagLaw D j := by
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
    change D = Bᴴ * B at hB
    subst D
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i _
    simp only [diagLaw,column,Complex.ofReal_re]
    rw [mul_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul,conjTranspose_apply,norm_star]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  simpa only [← sum_mul,total,one_mul] using a

def discard (X : AgeChannel.Box F R) : Matrix R R ℂ :=
  Matrix.of fun i j => ∑ a, X (a,i) (a,j)

def fresh (D : Matrix F F ℂ) (X : AgeChannel.Box F R) : AgeChannel.Box F R :=
  Matrix.of fun i j => D i.1 j.1 * discard X i.2 j.2

theorem tensor (D : Matrix F F ℂ) (X : AgeChannel.Box F R) :
    power (fresh D X) = power D * power (discard X) := by
  simp only [power,fresh,Matrix.of_apply,Fintype.sum_prod_type,norm_mul,mul_pow]
  simp only [← mul_sum,← sum_mul]

theorem loss (X : AgeChannel.Box F R) :
    power (discard X) ≤ (Fintype.card F : ℝ) * power X := by
  have a (j i : R) : ‖discard X i j‖^2 ≤
      (Fintype.card F : ℝ) * ∑ b, ‖X (b,i) (b,j)‖^2 := by
    rw [discard,Matrix.of_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    rw [← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  refine (sum_le_sum fun j _ => sum_le_sum fun i _ => a j i).trans ?_
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [power,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  exact single_le_sum (f := fun i => ∑ y, ‖X (i, y) (b, j)‖ ^ 2) (fun i _ => by positivity) (mem_univ b)

def normalized (X : Matrix S S ℂ) := power X / Fintype.card S

theorem charge [DecidableEq F] [DecidableEq R] (D : Matrix F F ℂ)
    (X U : AgeChannel.Box F R) (unit : Uᴴ * U = 1) :
    normalized (U * fresh D X * Uᴴ) ≤
      (Fintype.card F : ℝ) * power D * normalized X := by
  unfold normalized
  rw [rotate U _ unit,tensor,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm (Fintype.card F : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (loss X) (positive D)

theorem logarithmic [DecidableEq F] [DecidableEq R] {D : Matrix F F ℂ} (h : density D)
    (X U : AgeChannel.Box F R) (unit : Uᴴ * U = 1) (k : ℕ)
    (dim : Fintype.card F = 2^k) (alive : 0 < normalized (U * fresh D X * Uᴴ)) :
    Real.log (normalized (U * fresh D X * Uᴴ)) ≤
      Real.log (normalized X) + k * Real.log 2 := by
  have a : 0 ≤ normalized X := div_nonneg (positive X) (by positivity)
  have b := charge D X U unit
  rw [dim,Nat.cast_pow,Nat.cast_ofNat] at b
  have c := b.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^k) (purity h)) a)
  have e : 0 < normalized X := pos_of_mul_pos_right (alive.trans_le c) (by positivity)
  simpa only [Real.log_mul (by positivity : (2:ℝ)^k ≠ 0) e.ne',Real.log_pow,
    add_comm] using Real.log_le_log alive c

#print axioms trace_power
#print axioms rotate
#print axioms purity
#print axioms tensor
#print axioms loss
#print axioms charge
#print axioms logarithmic
end PortPower
