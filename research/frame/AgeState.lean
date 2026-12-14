import AgeEcho
import Mathlib.Analysis.Matrix.Order

/- Use positivity and unit trace only at the start. The diagonal is
   a probability law, and every entry has magnitude at most one. -/
noncomputable section
open Finset Matrix AgeNoise
open scoped MatrixOrder ComplexOrder
namespace AgeState
variable {S : Type} [Fintype S] [DecidableEq S]

def density (M : Matrix S S ℂ) := M.PosSemidef ∧ M.trace = 1
def diagLaw (M : Matrix S S ℂ) (a : S) := (M a a).re

omit [DecidableEq S] in
theorem column (B : Matrix S S ℂ) (a : S) :
    (Bᴴ * B) a a = ((∑ i, ‖B i a‖^2 : ℝ) : ℂ) := by
  simp only [mul_apply,conjTranspose_apply,Complex.star_def,Complex.ofReal_sum,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem entries {M : Matrix S S ℂ} (h : density M) :
    AgeEcho.Law (diagLaw M) ∧ (∀ a, M a a = (diagLaw M a : ℂ)) ∧
      ∀ a b, ‖M a b‖ ≤ 1 := by
  obtain ⟨pos,t⟩ := h
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  change M = Bᴴ * B at hB
  subst M
  have d (a : S) : diagLaw (Bᴴ * B) a = ∑ i, ‖B i a‖^2 := by
    rw [diagLaw,column,Complex.ofReal_re]
  have p (a : S) : 0 ≤ diagLaw (Bᴴ * B) a := by rw [d]; positivity
  have z : ∑ a, diagLaw (Bᴴ * B) a = 1 := by
    simpa [Matrix.trace,Matrix.diag,diagLaw] using congrArg Complex.re t
  have u (a : S) : ∑ i, ‖B i a‖^2 ≤ 1 := by
    rw [← d]
    exact (single_le_sum (fun i _ => p i) (mem_univ a)).trans_eq z
  refine ⟨⟨p,z⟩,fun a => by rw [d,column],?_⟩
  intro a b
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖B i a‖^2 + ‖B i b‖^2)/2 := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,conjTranspose_apply,norm_star]
      nlinarith [sq_nonneg (‖B i a‖-‖B i b‖)]
    _ ≤ _ := by rw [← sum_div,sum_add_distrib]; linarith [u a,u b]

#print axioms column
#print axioms entries
end AgeState
