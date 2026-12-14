import Labels

noncomputable section
open scoped RealInnerProductSpace Matrix ComplexOrder
open Spill HermitianMat QuantumMemory Real
namespace Blend
variable {A : Type*} [Fintype A] [DecidableEq A]
def gain (x g : MState A) := ⟪x.M, x.M.log - g.M.log⟫

theorem cost {x g : MState A} {p : ℝ} (hp : 0 < p) (h : p ≤ 1) (dom : p • x.M ≤ g.M) :
    0 ≤ gain x g ∧ gain x g ≤ log p⁻¹ := by
  have k := ker_antitone (smul_nonneg hp.le x.nonneg) dom
  rw [ker_pos_smul _ hp.ne'] at k
  refine ⟨inner_log_sub_log_nonneg k, ?_⟩
  have b := smul_le_smul_of_nonneg_left dom (inv_nonneg.mpr hp.le)
  rw [inv_smul_smul₀ hp.ne'] at b
  have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (qRelativeEnt_op_le b)
  rw [qRelativeEnt_ker k, EReal.coe_ennreal_ofReal] at e
  have l := log_nonneg (one_le_inv₀ hp |>.2 h)
  simp only [EReal.coe_le_coe_iff] at e
  exact (le_max_iff.mp e).elim id (fun r => r.trans l)

theorem identity (x y g : MState A) {p q : ℝ} (eq : p • x.M + q • y.M = g.M) :
    Sᵥₙ g - (p*Sᵥₙ x+q*Sᵥₙ y) = p*gain x g + q*gain y g := by
  have e := congrArg (fun M => ⟪M,g.M.log⟫) eq
  simp only [inner_add_left, real_inner_smul_left] at e
  simp only [gain, inner_sub_right, Sᵥₙ_eq_neg_trace_log]
  rw [real_inner_comm x.M x.M.log, real_inner_comm y.M y.M.log, real_inner_comm g.M g.M.log]
  linarith

theorem mixture (x y g : MState A) {p : ℝ} (hp : 0 < p) (h : p < 1)
    (eq : p • x.M + (1-p) • y.M = g.M) :
    0 ≤ Sᵥₙ g - (p*Sᵥₙ x+(1-p)*Sᵥₙ y) ∧
    Sᵥₙ g - (p*Sᵥₙ x+(1-p)*Sᵥₙ y) ≤ log 2 := by
  have hq := sub_pos.mpr h
  have a : p • x.M ≤ g.M := eq ▸ le_add_of_nonneg_right (smul_nonneg hq.le y.nonneg)
  have b : (1-p) • y.M ≤ g.M := eq ▸ le_add_of_nonneg_left (smul_nonneg hp.le x.nonneg)
  obtain ⟨xl,xh⟩ := cost hp h.le a
  obtain ⟨yl,yh⟩ := cost hq (sub_le_self 1 hp.le) b
  rw [identity _ _ _ eq]
  refine ⟨add_nonneg (mul_nonneg hp.le xl) (mul_nonneg hq.le yl), ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left xh hp.le)
    (mul_le_mul_of_nonneg_left yh hq.le)).trans (show binEntropy p ≤ log 2 from binEntropy_le_log_two)

theorem first (x g : MState A) {p : ℝ} (h : p < 1) (dom : p • x.M ≤ g.M) :
    ∃ y : MState A, p • x.M + (1-p) • y.M = g.M := by
  have q := sub_pos.mpr h
  refine ⟨⟨(1-p)⁻¹ • (g.M-p • x.M), smul_nonneg (by positivity) (sub_nonneg.mpr dom), ?_⟩, ?_⟩
  · rw [trace_smul, trace_sub, trace_smul, g.tr, x.tr, mul_one, inv_mul_cancel₀ q.ne']
  · exact (congrArg (p • x.M + ·) (smul_inv_smul₀ q.ne' (g.M-p • x.M))).trans
      (add_sub_cancel _ _)

theorem price (x g σ : MState A) {p : ℝ} (hp : 0 < p) (h : p < 1) (dom : p • x.M ≤ g.M) :
    p * (Sᵥₙ (pinching_map σ x) - Sᵥₙ x) ≤ Sᵥₙ (pinching_map σ g) - Sᵥₙ g + log 2 := by
  obtain ⟨y,eq⟩ := first x g h dom
  have c := (mixture x y g hp h eq).2
  let E := pinching_map σ
  have eq' : p • (E x).M + (1-p) • (E y).M = (E g).M := by
    have a := congrArg (PairTest.transfer E).act eq
    rw [map_add, map_smul, map_smul] at a
    exact a
  have d := (mixture (E x) (E y) (E g) hp h eq').1
  have e : 0 ≤ Sᵥₙ (E y) - Sᵥₙ y := by
    have t := coherence_cost y σ
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_zero, show E = pinching_map σ from rfl, ← t]
    exact EReal.coe_ennreal_nonneg _
  change p * (Sᵥₙ (E x) - Sᵥₙ x) ≤ Sᵥₙ (E g) - Sᵥₙ g + log 2
  linarith [mul_nonneg (sub_nonneg.mpr h.le) e]
#print axioms cost
#print axioms identity
#print axioms mixture
#print axioms first
#print axioms price
end Blend
