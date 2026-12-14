import Probe

noncomputable section
open scoped ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory HermitianMat Bend Secant Squeeze Dial Compare Probe
namespace Positive
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

theorem step (i : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn i y).M.mat.PosDef)
    {p : Prob} {s g : ℝ}
    (lo : 0 < 1-2*(p:ℝ)) (lt : 1-2*(p:ℝ) < s) (hi : s < 1)
    (ge : g = 1-(1-2*(p:ℝ))^2/s^2) (us : g/4 ≤ s) :
    (qRelativeEnt (bitPinch i x) (phase p i y)).toEReal ≤
      ((-Sᵥₙ x - ⟪x.M,y.M.log⟫ +
       (4*s^2+(s-Real.log (1-s)))/g*(Sᵥₙ (bitPinch i x)-Sᵥₙ x) : ℝ) : EReal) := by
  let d := 1-2*(p:ℝ)
  have sp := lo.trans lt
  have gp : 0 < g := by rw [ge]; exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  let R := bitPinch i x
  let M := (bitPinch i y).M
  let V := Dial.delta i y
  let D := -Sᵥₙ R - ⟪R.M,M.log⟫
  have dp : d ≤ 1 := (lt.trans hi).le
  obtain ⟨a,c⟩ := ends i y pos pos'
  have B : (phase p i y).M = M+d • V := (Site.endpoints p i y).2.2.1.symm
  have k : (phase p i y).M.mat.PosDef := by rw [B]; exact (even a c lo.le dp).1
  rw [score _ _ k]
  apply EReal.coe_le_coe_iff.mpr
  apply exact_price (show 0 < g/4 by positivity)
  intro t ht tu
  have ts := tu.trans us
  have ti := ts.trans_lt hi
  have bp : 0 < b s t := by
    unfold b
    exact sub_pos.mpr (lt_of_le_of_lt (Real.log_nonpos (by linarith) (by linarith))
      (mul_pos sp (inv_pos.mpr (by linarith))))
  let Φ := phase (dial s sp.le hi.le) i
  obtain ⟨X,Y,Y0,Y1,f,w,e⟩ := receipt (g := g) (Φ x) R (measured i x _)
    (debt M V t s) (low a c ht ts hi.le) (cap a c ht ts hi) bp
  have smallz (z : ℝ) (hz : 0 ≤ z) (zs : z ≤ s) :
      s^2*⟪R.M,debt M V t z⟫ ≤ z^2*⟪R.M,debt M V t s⟫ :=
    Squeeze.small a c R.nonneg (Dial.pairs i x y pos pos' ht.le ti.le)
      (Dial.pairs i x y pos pos' hz (zs.trans hi.le))
      (Dial.pairs i x y pos pos' sp.le hi.le) sp hi.le hz zs
  refine TwoBudgets.mirror (M := D) sp gp bp Y0 Y1 f (smallz (g/4) (by positivity) us)
    (first i x y pos pos' ht tu (us.trans hi.le)) e ?_ ?_
  · unfold b
    rw [← w]
    exact both i x y pos pos' ht ts hi.le
  have h := (le_div_iff₀' (sq_pos_of_pos sp)).mpr (smallz d lo.le lt.le)
  rw [mul_div_right_comm] at h
  rw [ge, sub_sub_cancel,B]
  rw [price (Dial.pairs i x y pos pos' ht.le ti.le)] at h
  unfold D
  linarith
#print axioms step
end Positive
