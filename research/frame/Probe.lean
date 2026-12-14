import Compare
import TwoBudgets

noncomputable section
open scoped ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory HermitianMat Bend Secant Squeeze Dial Compare
namespace Probe
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem receipt (X Y : MState A) {cost b g : ℝ}
    (d : (qRelativeEnt X Y).toEReal ≤ (cost : EReal))
    (H : Bend.H A) (lo : 0 ≤ H) (hi : H ≤ b • 1) (hb : 0 < b) :
    ∃ x y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ⟪Y.M,H⟫ = b*y ∧ ⟪X.M,H⟫ = b*x ∧
      -g*x - Real.log (1-y+y*Real.exp (-g)) ≤ cost := by
  let P := b⁻¹ • H
  have u : 0 ≤ P := smul_nonneg (inv_nonneg.mpr hb.le) lo
  have v : P ≤ 1 := by
    simpa only [inv_smul_smul₀ hb.ne'] using smul_le_smul_of_nonneg_left hi (inv_nonneg.mpr hb.le)
  let W : POVM Bool A := {
    mats := fun i => if i then P else 1-P
    nonneg := fun i => by cases i; exact sub_nonneg.mpr v; exact u
    normalized := by rw [Fintype.sum_bool]; simp }
  have f (z : MState A) : ⟪z.M,H⟫ = b*(W.measure z true : ℝ) := by
    change ⟪z.M,H⟫ = b*⟪P,z.M⟫
    unfold P
    rw [real_inner_comm,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
  exact ⟨_,_,(W.measure Y true).2.1,(W.measure Y true).2.2,f Y,f X,Tilt.test W X Y g d⟩
#print axioms receipt
end Probe
