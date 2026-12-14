import Bank
import Mask
import Uniform

/- The columns are the sign words in the sealed protocol. The one possible
   reference label carries no information. Reading the columns undoes writing. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap RealInnerProductSpace
open Majority Vote Finset QuantumMemory SealedMemory
namespace Alphabet
abbrev Space (n : ℕ) := Unit × Wire n
variable {n : ℕ}

def letters (n : ℕ) : Matrix (Space n) (Word n) ℂ :=
  Matrix.of fun x s => (column s x.2 : ℂ)

theorem gram (n : ℕ) : (letters n)ᴴ * letters n = 1 := by
  ext s t
  have h := congrArg Complex.ofReal (orthogonal s t)
  simpa [letters,Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    apply_ite Complex.ofReal] using h

theorem full (n : ℕ) : letters n * (letters n)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simp [Space,Word,Wire]))).mp (gram n)

def put (n : ℕ) := Bank.iso _ (gram n)
def get (n : ℕ) := Bank.iso (letters n)ᴴ (by rw [Matrix.conjTranspose_conjTranspose,full])

theorem back (x : MState (Word n)) : get n (put n x) = x := by
  apply MState.ext
  apply HermitianMat.ext
  change (letters n)ᴴ * (letters n * x.m * (letters n)ᴴ) * ((letters n)ᴴ)ᴴ = x.m
  rw [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    gram,Matrix.one_mul,Matrix.mul_assoc,gram,Matrix.mul_one]

def encode (q : ProbDistribution (Word n)) := put n (MState.ofClassical q)

theorem cell (q : ProbDistribution (Word n)) (x y : Space n) :
    (encode q).m x y = (↑(∑ s, (q s : ℝ)*column s x.2*column s y.2) : ℂ) := by
  change (letters n * (MState.ofClassical q).m * (letters n)ᴴ) x y = _
  rw [← MState.mat_M,MState.coe_ofClassical,HermitianMat.diagonal_mat]
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,letters, Matrix.of_apply,
    Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => z * (column i y.2 : ℂ)) (mul_comm _ _)

theorem by_mask (p : Prob) (q : ProbDistribution (Word n)) (x y : Wire n) :
    (∑ m : Word n, weight p m * Vote.phase m x * Vote.phase m y) *
      (∑ s, (q s : ℝ)*column s x*column s y) =
    ∑ s, (Mask.noisy p q s : ℝ)*column s x*column s y := by
  simp_rw [Mask.entry, sum_mul]
  rw [sum_comm (f := fun s m => weight p m * (q (Mask.swap m s) : ℝ) * column s x * column s y)]
  apply sum_congr rfl
  intro m _
  rw [mul_sum, ← Mask.shift m (fun s => weight p m * (q (Mask.swap m s) : ℝ) * column s x * column s y)]
  apply sum_congr rfl
  intro s _
  rw [Mask.twice, ← Mask.toggle, ← Mask.toggle]
  ring

theorem channel (p : Prob) (q : ProbDistribution (Word n)) :
    ((CPTPMap.id (dIn := Unit)).prod (boxNoise p (List.finRange n))) (encode q) =
      encode (Mask.noisy p q) := by
  apply MState.ext
  apply HermitianMat.ext
  ext x y : 1
  rw [MState.mat_M,MState.mat_M,layer,Mask.all,cell,cell,← Complex.ofReal_mul,by_mask]
#print axioms back
#print axioms channel
end Alphabet
