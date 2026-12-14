import AgeRisk
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/- Work in the computational basis. The entry on a matrix unit gives
   the tensor product channel by multiplying the single-site entries. -/
noncomputable section
open Finset AgeRisk Matrix
open scoped ComplexConjugate
namespace AgeNoise
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]

def cell (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of (fun x y => if x = a ∧ y = b then 1 else 0)

def dep (q : ℝ) (M : Matrix Bool Bool ℂ) :=
  (q:ℂ) • M + ((1-(q:ℂ))/2 * M.trace) • (1 : Matrix Bool Bool ℂ)

theorem one (q : ℝ) (a x y : Bool) :
    dep q (cell a a) x y = if x = y then (prob q (xor a x) : ℂ) else 0 := by
  cases a <;> cases x <;> cases y <;>
    simp [dep,cell,Matrix.trace,Matrix.diag,prob] <;> ring

def layer (q : ℝ) (bits : S ≃ (I → Bool)) (M : Matrix S S ℂ) : Matrix S S ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, M a b *
    ∏ i, dep q (cell (bits a i) (bits b i)) (bits x i) (bits y i)

def classical (p : S → ℝ) : Matrix S S ℂ := Matrix.diagonal fun x => (p x : ℂ)
def kernel (q : ℝ) (bits : S ≃ (I → Bool)) (a x : S) :=
  ∏ i, prob q (xor (bits a i) (bits x i))
def noisy (q : ℝ) (bits : S ≃ (I → Bool)) (p : S → ℝ) (x : S) :=
  ∑ a, p a * kernel q bits a x

theorem diagonal (q : ℝ) (bits : S ≃ (I → Bool)) (p : S → ℝ) :
    layer q bits (classical p) = classical (noisy q bits p) := by
  ext x y
  simp only [layer,of_apply,classical,diagonal_apply,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true,one]
  by_cases e : x = y
  · subst y
    simp [noisy,kernel]
  · obtain ⟨i,ne⟩ := Function.ne_iff.mp (bits.injective.ne e)
    rw [if_neg e]
    apply sum_eq_zero
    intro a _
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg ne]),mul_zero]

def unit (g : Equiv.Perm S) : Matrix S S ℂ :=
  Matrix.of fun x y => if g y = x then 1 else 0

omit [Fintype S] in
theorem inverse (g : Equiv.Perm S) : (unit g)ᴴ = unit g.symm := by
  ext x y
  simp [unit,Matrix.conjTranspose_apply,eq_comm]
  by_cases e : y = g x
  · subst y; simp
  · have h : x ≠ g.symm y := fun he => e (by rw [he,Equiv.apply_symm_apply])
    rw [if_neg e,if_neg h]

theorem unitary (g : Equiv.Perm S) : (unit g)ᴴ * unit g = 1 ∧ unit g * (unit g)ᴴ = 1 := by
  have e (f : Equiv.Perm S) : unit f * unit f.symm = 1 := by
    ext x y
    simp [unit,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  rw [inverse]
  exact ⟨e g.symm,e g⟩

theorem permute (g : Equiv.Perm S) (M : Matrix S S ℂ) (x y : S) :
    (unit g * M * (unit g)ᴴ) x y = M (g.symm x) (g.symm y) := by
  rw [inverse]
  simp [unit,Matrix.mul_apply,← Equiv.eq_symm_apply]
  simp [← Equiv.symm_apply_eq]

#print axioms one
#print axioms diagonal
#print axioms unitary
#print axioms permute
end AgeNoise
