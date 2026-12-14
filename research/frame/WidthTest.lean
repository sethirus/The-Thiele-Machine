import FairWidth
import RefillRun

/- Apply the same sign test to every fixed mask. Output is real
   between zero and two, with fair mean at least the surviving mass. -/
noncomputable section
open scoped Matrix MatrixMap ComplexOrder RealInnerProductSpace
open Finset Real Majority PairTest Joined Spill SealedMemory HermitianMat
namespace WidthTest
variable {n t : ℕ} {p : Prob} {δ : ℝ}
abbrev Space (n : ℕ) := Safe × Wire n

def Z (s : Word n) : Matrix (Space n) (Space n) ℂ :=
  Matrix.diagonal fun i => (Vote.phase s i.2 : ℂ)

theorem self (s : Word n) : (Z s)ᴴ = Z s := by
  simp [Z,Matrix.diagonal_conjTranspose]

theorem gram (s : Word n) : (Z s)ᴴ * Z s = 1 := by
  rw [self, Z,Matrix.diagonal_mul_diagonal]
  have e (x : Wire n) : Vote.phase s x * Vote.phase s x = 1 := by
    unfold Vote.phase
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    unfold Vote.sign
    split <;> norm_num
  ext i j
  by_cases h : i = j <;> simp [h,Matrix.one_apply,← Complex.ofReal_mul,e]

def mask (s : Word n) := transfer (Bank.iso _ (gram s))

theorem expand (p : Prob) (x : MState (Space n)) :
    (layer n p).act (pt x) =
      ∑ s ∈ (univ : Word n).powerset, weight p s • (mask s).act (pt x) := by
  rw [layer,PairTest.channel]
  apply HermitianMat.ext
  ext i j : 1
  simp only [HermitianMat.mat_finset_sum, Matrix.sum_apply, mat_smul,Matrix.smul_apply]
  change (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x).m
      (j.1,i.2) (i.1,j.2) = _
  rw [Vote.layer,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  change _ = weight p s • (Z s * (pt x).mat * (Z s)ᴴ) i j
  rw [self,Z,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [PairTest.pt,mat_mk,Matrix.of_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

def prize (x : MState (Space n)) (P : H (Space n)) (s : Word n) :=
  wrong (mask s) P (pt x)⁺ (pt x)⁻

theorem pay (p : Prob) (x : MState (Space n)) (P : H (Space n)) :
    (∑ s ∈ (univ : Word n).powerset, weight p s * prize x P s) =
      (pt x)⁻.trace + ⟪(layer n p).act (pt x),P⟫ := by
  simp only [prize,balance,mul_add,sum_add_distrib,← sum_mul,Majority.mass,one_mul,
    expand,sum_inner,real_inner_smul_left]

theorem hit (x : MState (Space n)) (P : H (Space n)) (pos : 0 ≤ P) :
    (pt x)⁻.trace ≤ ∑ s ∈ (univ : Word n).powerset, weight (1/2) s * prize x P s := by
  refine (le_add_of_nonneg_right (inner_ge_zero (wash x) pos)).trans_eq ?_
  exact (pay fair x P).symm

theorem bound (x : MState (Space n)) (P : H (Space n))
    (hp : 0 ≤ P) (hq : 0 ≤ 1-P) (low : (pt x)⁻.trace ≤ 1/2) (s : Word n) :
    0 ≤ prize x P s ∧ prize x P s ≤ 2 := by
  obtain ⟨a,b⟩ := bounded (mask s) hp hq (pt x).posPart_nonneg (pt x).negPart_nonneg
  have h : (pt x)⁺.trace - (pt x)⁻.trace = 1 := by
    rw [← trace_sub, HermitianMat.posPart_add_negPart,pt_one]
  exact ⟨a,b.trans (by linarith)⟩

#print axioms self
#print axioms gram
#print axioms expand
#print axioms pay
#print axioms hit
#print axioms bound
end WidthTest
