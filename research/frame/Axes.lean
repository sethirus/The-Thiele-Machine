import Bank
import Uniform

/- A different involution may be chosen at each site. No joint
   eigenbasis is needed to apply the comparison. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap
open QuantumMemory SealedMemory
namespace Axes
variable {A : Type*} [Fintype A] [DecidableEq A]

def sign (b : A → Bool) : Matrix A A ℂ :=
  Matrix.diagonal (fun i => if b i then -1 else 1)

theorem basis (U : Matrix A A ℂ) (h : U.IsHermitian) (sq : U*U = 1) :
    ∃ (V : Matrix A A ℂ) (b : A → Bool),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V * U * Vᴴ = sign b := by
  let V := (h.eigenvectorUnitary : Matrix A A ℂ)ᴴ
  have l : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_conjTranspose]
    exact h.eigenvectorUnitary.2.2
  have r : V * Vᴴ = 1 := mul_eq_one_comm.mp l
  let d := (RCLike.ofReal : ℝ → ℂ) ∘ h.eigenvalues
  have e : V * U * Vᴴ = Matrix.diagonal d := by
    unfold V
    rw [Matrix.conjTranspose_conjTranspose]
    have a := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at a
    exact a
  have a : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [← e,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,
      l,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc V U,sq,Matrix.mul_one,r]
  refine ⟨V,fun i => decide (d i = -1),l,r,?_⟩
  rw [e,sign]
  congr 1
  funext i
  have k := congrArg (fun X => X i i) a
  simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at k
  have j : d i = 1 ∨ d i = -1 := sq_eq_one_iff.mp (by rwa [pow_two])
  rcases j with j|j <;> simp [j]

def put (V : Matrix A A ℂ) (l : Vᴴ * V = 1) := Bank.iso V l
def get (V : Matrix A A ℂ) (r : V * Vᴴ = 1) :=
  Bank.iso Vᴴ (by rw [Matrix.conjTranspose_conjTranspose,r])

variable (V : Matrix A A ℂ) (l : Vᴴ * V = 1) (r : V * Vᴴ = 1)

theorem back (x : MState A) : get V r (put V l x) = x := by
  apply MState.ext
  apply HermitianMat.ext
  change Vᴴ * (V * x.m * Vᴴ) * (Vᴴ)ᴴ = x.m
  rw [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    l,Matrix.one_mul,Matrix.mul_assoc,l,Matrix.mul_one]

include r in
theorem keep (x y : MState A) : qRelativeEnt (put V l x) (put V l y) = qRelativeEnt x y := by
  apply le_antisymm (sandwichedRenyiEntropy_DPI_eq_one _ _ (put V l))
  have a := sandwichedRenyiEntropy_DPI_eq_one (put V l x) (put V l y) (get V r)
  rwa [back,back] at a

variable [Nonempty A]
include r in
theorem price (x : MState A) : Sᵥₙ (put V l x) = Sᵥₙ x := by
  have a : (put V l).map 1 = 1 := by
    change V * 1 * Vᴴ = 1
    rwa [Matrix.mul_one]
  have b : (get V r).map 1 = 1 := by
    change Vᴴ * 1 * (Vᴴ)ᴴ = 1
    rwa [Matrix.mul_one,Matrix.conjTranspose_conjTranspose]
  have e := control_entropy _ (unital_uniform (get V r) b) (put V l x)
  rw [back] at e
  exact le_antisymm e (control_entropy _ (unital_uniform (put V l) a) x)
#print axioms basis
#print axioms keep
#print axioms price
end Axes
