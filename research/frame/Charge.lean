import Fresh
import Blend
import Joined
noncomputable section
open scoped Matrix ComplexOrder
open HermitianMat Spill QuantumMemory SealedMemory PairTest Joined
namespace Charge
variable {n : ℕ}

theorem dominate {U V : H (Safe × Wire n)} {a : ℝ} (x : MState (Safe × Wire n))
    (u : U ≤ a • Margin.W x) (v : V ≤ a • Margin.W x) :
    Labels.block U V ≤ (4*a) • (Fresh.pour Safe (Wire n) (MState.uniform (d := Label)) x).M := by
  rw [mul_comm, mul_smul, Fresh.fair, ← sub_nonneg]
  have h := Labels.pos (sub_nonneg.mpr u) (sub_nonneg.mpr v)
  apply le_trans h
  apply le_of_eq
  apply HermitianMat.ext
  simp only [Labels.block, mat_sub, mat_add, mat_smul, conj_apply_mat, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  abel

theorem paid {δ : ℝ} (d : 0 < δ) : charged n δ := by
  intro x lo hi
  obtain ⟨U,V,u,v,ux,vx,uw,vw,loss⟩ := Margin.retain x safe_two d
  refine ⟨U,V,u,v,ux,vx,loss,?_⟩
  intro J lab
  let w := U.trace + V.trace
  let a := 4/δ
  let g := Fresh.pour Safe (Wire n) (MState.uniform (d := Label)) x
  have tw : w ≤ 2 ∧ 0 < w := by
    have z := trace_nonneg (sub_nonneg.mpr ux)
    have y := trace_nonneg (sub_nonneg.mpr vx)
    have e := congrArg (fun b : H (Safe × Wire n) => b.trace) (HermitianMat.posPart_add_negPart (pt x))
    dsimp only at e
    rw [trace_sub, pt_one] at e
    rw [trace_sub] at z y
    rw [trace_sub, trace_sub] at loss
    unfold w
    constructor <;> linarith
  have big : 2 < 4*a := by
    unfold a
    rw [← mul_div_assoc, lt_div_iff₀ d]
    linarith
  have pos : 0 < 4*a := by linarith
  have dom : w • J.M ≤ (4*a) • g.M := by
    unfold w
    rw [lab]
    exact dominate x uw vw
  have small : (w/(4*a)) • J.M ≤ g.M := by
    rw [div_eq_inv_mul, mul_smul]
    simpa only [inv_smul_smul₀ pos.ne'] using
      smul_le_smul_of_nonneg_left dom (inv_nonneg.mpr pos.le)
  have bound := Blend.price J g (Fresh.soap Label (Wire n)) (div_pos tw.2 pos)
    ((div_lt_one pos).mpr (tw.1.trans_lt big)) small
  have less := Fresh.less (MState.uniform (d := Label)) x
  have r := mul_le_mul_of_nonneg_left (bound.trans (add_le_add_left less (Real.log 2))) pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne'] at r
  unfold coherence TickBudget.coherence
  rw [erased_all, erased_all]
  exact r

open Real in
theorem upper {p : Prob} {δ K : ℝ}
    (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (enc : CPTPMap Safe (Wire n)) (Λ : CPTPMap (Wire n) Safe)
    (step : Events.One (Label × Wire n) p K)
    (dp : 0 < δ) (kp : 0 ≤ K)
    (noisePos : 0 < 1-(1-2*(p:ℝ))^2)
    (dial : SingleSiteDial 1 n p) (unital : ∀ j, (Φ j).map 1 = 1)
    (hn : 1 < (n:ℝ)) (large : -4*Real.log (2*Joined.A δ K) ≤ Real.log n)
    {t : ℕ} (tp : 0 < t)
    (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    (t:ℝ) ≤ max 2 (8*slope p δ K) * n / Real.log n :=
  Joined.upper Φ enc Λ step (paid dp) dp kp noisePos dial unital hn large tp endtest
#print axioms dominate
#print axioms paid
#print axioms upper
end Charge
