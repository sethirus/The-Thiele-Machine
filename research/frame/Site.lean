import Edge
import ThieleBook.SealedMemory

/- A phase flip exchanges the two endpoints without changing the entropy. The even bound therefore controls one site, including any reference. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory
namespace Site
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def turn (b : A → Bool) := phase (1 : Prob) b

omit [Nonempty A] in
theorem twice (b : A → Bool) (x : MState A) :
    turn b (turn b x) = x := by
  apply MState.ext
  apply HermitianMat.ext
  ext i j : 1
  change (turn b (turn b x)).m i j = x.m i j
  simp only [turn,phase_entries]
  split <;> norm_num

theorem same (b : A → Bool) (x : MState A) : Sᵥₙ (turn b x) = Sᵥₙ x := by
  have h : (turn b).map 1 = 1 := by
    ext i j : 1
    rw [turn, phase_map_entries]
    by_cases c : i = j <;> simp [c,Matrix.one_apply]
  have f := control_entropy _ (unital_uniform (turn b) h)
  exact le_antisymm ((f (turn b x)).trans_eq (congrArg Sᵥₙ (twice b x))) (f x)

theorem endpoints (p : Prob) (b : A → Bool) (x : MState A) :
    let M := (bitPinch b x).M
    let V := x.M-M
    let z := 1-2*(p:ℝ)
    M+V = x.M ∧ M-V = (turn b x).M ∧ M+z • V = (phase p b x).M ∧
    M-z • V = (turn b (phase p b x)).M := by
  intro M V z
  unfold V M z
  rw [← half_phase]
  refine ⟨add_sub_cancel _ _, ?_, ?_, ?_⟩ <;>
    apply HermitianMat.ext <;> ext i j : 1 <;>
    simp only [HermitianMat.mat_add,HermitianMat.mat_sub,HermitianMat.mat_smul,Matrix.smul_apply,
      MState.mat_M,Matrix.add_apply,Matrix.sub_apply,turn,phase_entries, Complex.real_smul] <;>
    by_cases h : b i = b j <;> norm_num [h]

omit [Nonempty A] in
theorem flip (x : MState A) : ⟪x.M,x.M.log⟫ = -Sᵥₙ x := by
  rw [Sᵥₙ_eq_neg_trace_log, neg_neg, real_inner_comm]

theorem site (p : Prob) (b : A → Bool) (x : MState A) :
    Sᵥₙ (bitPinch b (phase p b x)) - Sᵥₙ (phase p b x) ≤
      (1-2*(p:ℝ))^2 * (Sᵥₙ (bitPinch b x)-Sᵥₙ x) := by
  let M := (bitPinch b x).M
  let V := x.M-M
  let z := 1-2*(p:ℝ)
  obtain ⟨a,c,d,e⟩ := endpoints p b x
  have pos : 0 ≤ M+V := by rw [a]; exact x.nonneg
  have neg : 0 ≤ M-V := by rw [c]; exact (turn b x).nonneg
  have h : Shape.more M (z • V) ≤ z^2 * Shape.more M V := by
    have u := p.2
    have v : |z| ≤ 1 := abs_le.mpr (by unfold z; constructor <;> linarith [u.1,u.2])
    have s := Edge.dial pos neg (abs_nonneg _) v
    rw [sq_abs] at s
    rcases le_total 0 z with l|l
    · rwa [abs_of_nonneg l] at s
    rw [abs_of_nonpos l,neg_smul] at s
    have f : Shape.more M (-(z • V)) = Shape.more M (z • V) := by
      unfold Shape.more
      rw [sub_neg_eq_add,← sub_eq_add_neg, add_comm _ (⟪M+z • V,(M+z • V).log⟫)]
    rwa [f] at s
  unfold Shape.more at h
  rw [a,c,d,e] at h
  simp only [M,flip,same] at h
  rw [pinch_after_phase]
  unfold z at h
  linarith

theorem all (k n : ℕ) (p : Prob) : SingleSiteDial k n p := by
  intro i x
  unfold TickBudget.defect erase noise
  exact site p (fun z : (Fin k → Bool) × (Fin n → Bool) => z.2 i) x

#print axioms site
#print axioms all
end Site
