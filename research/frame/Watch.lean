import Mask
import Events

/- Any binary experiment based on the word alone, with fresh randomness.
   Keep the same reader on the two sides of the comparison. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Majority Real HermitianMat
namespace Watch
variable {n : ℕ}

def test (f : Word n → Prob) : POVM Bool (Word n) where
  mats b := if b then diagonal ℂ (fun s => (f s : ℝ))
                 else diagonal ℂ (fun s => 1-(f s : ℝ))
  nonneg := by
    intro b
    cases b <;> simp [zero_le_iff, diagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast (f i).2.2
  normalized := by
    simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,← diagonal_add]
    rw [← diagonal_one (𝕜 := ℂ)]
    congr 1
    funext s
    simp

def chance (f : Word n → Prob) (q : ProbDistribution (Word n)) :=
  ∑ s, (f s : ℝ)*(q s : ℝ)

theorem read (f : Word n → Prob) (q : ProbDistribution (Word n)) :
    ((test f).measure (MState.ofClassical q) true : ℝ) = chance f q := by
  change ⟪diagonal ℂ (fun s => (f s : ℝ)), (MState.ofClassical q).M⟫ = _
  rw [MState.coe_ofClassical,inner_eq_re_trace,diagonal_mat,diagonal_mat,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [chance]
#print axioms read
end Watch
