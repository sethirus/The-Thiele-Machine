import ThieleBook.MemoryChannels
import QuantumInfo.Finite.Pinching

noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix ComplexOrder

namespace QuantumMemory
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] [DecidableEq B]

/-- Pinching by a classical label leaves precisely the matrix blocks with
    equal labels. The completeness of the projectors handles degeneracies. -/
theorem pinching_entries (r : ProbDistribution A) (ρ : MState A) (i j : A) :
    (pinching_map (MState.ofClassical r) ρ).m i j =
      if r i = r j then ρ.m i j else 0 := by
  classical
  let σ := MState.ofClassical r
  let w (k : spectrum ℝ σ.m) (x : A) : ℂ := if (r x : ℝ) = k.val then 1 else 0
  have kmat (k : spectrum ℝ σ.m) : (pinching_kraus σ k).mat = Matrix.diagonal (w k) := by
    unfold pinching_kraus
    simp [σ, MState.coe_ofClassical, HermitianMat.cfc_diagonal, HermitianMat.diagonal_mat,
      w, Function.comp_def, apply_ite]
  have norm : ∑ k : spectrum ℝ σ.m, w k i = 1 := by
    have h := congrArg (fun X : HermitianMat A ℂ => X.mat i i) (pinching_sum σ)
    simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one, kmat, Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using h
  have entry : (pinching_map σ ρ).m i j =
      ∑ k : spectrum ℝ σ.m, w k i * ρ.m i j * w k j := by
    have h := congrArg (fun X : Matrix A A ℂ => X i j) (pinching_eq_sum_conj σ ρ)
    simpa only [kmat, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, MState.mat_M] using h
  change (pinching_map σ ρ).m i j = _
  rw [entry]
  split_ifs with eq
  · calc
      _ = ∑ k : spectrum ℝ σ.m, ρ.m i j * w k i := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases z : (r j : ℝ) = k.val <;> simp [w, eq, z]
      _ = _ := by rw [← Finset.mul_sum,norm,mul_one]
  · apply Finset.sum_eq_zero
    intro k _
    by_cases z : (r i : ℝ) = k.val
    · have zz : (r j : ℝ) ≠ k.val := by
        intro h
        apply eq
        exact Subtype.ext (z.trans h.symm)
      simp [w,z,zz]
    · simp [w,z]

/-- A diagonal block of a density is positive even when its trace is zero. -/
def block (ρ : MState (R × A)) (j : A) : Matrix R R ℂ :=
  ρ.m.submatrix (fun i => (i,j)) (fun i => (i,j))

def basisState (j : A) : MState A := MState.ofClassical (ProbDistribution.constant j)

private theorem basis_entry (j x y : A) :
    (basisState j).m x y = if x=y ∧ j=x then 1 else 0 := by
  change Matrix.diagonal (fun z => ((ProbDistribution.constant j z : ℝ) : ℂ)) x y = _
  by_cases h : x=y
  · subst y
    by_cases k : j=x <;> simp [ProbDistribution.constant_eq, k]
  · simp [h]

def fullLabel [Nonempty R] [Nonempty A] : ProbDistribution (R × A) :=
  labels fun z => ((Fintype.equivFin A z.2 : Fin (Fintype.card A)) : ℕ)

private theorem same_record [Nonempty R] [Nonempty A] (u v : R × A) :
    fullLabel u = fullLabel v ↔ u.2=v.2 := by
  rw [fullLabel,labels_eq]
  constructor
  · intro h
    exact (Fintype.equivFin A).injective (Fin.ext h)
  · exact fun h => congrArg (fun a => ((Fintype.equivFin A a : Fin _) : ℕ)) h

def bitPinch [Nonempty A] (b : A → Bool) : CPTPMap A A :=
  pinching_map (MState.ofClassical (labels fun i => (b i).toNat))

def eraseBits [Nonempty A] : List (A → Bool) → MState A → MState A
  | [], ρ => ρ
  | b :: bs, ρ => bitPinch b (eraseBits bs ρ)

private theorem bool_nat_inj (x y : Bool) : x.toNat = y.toNat ↔ x=y := by
  cases x <;> cases y <;> decide

/-- A fair phase flip is exactly one-bit pinching, including arbitrary
    reference indices on which the bit test does not depend. -/
theorem half_phase [Nonempty A] (b : A → Bool) (ρ : MState A) :
    phase ⟨1 / 2, by constructor <;> norm_num⟩ b ρ = bitPinch b ρ := by
  apply MState.ext
  apply HermitianMat.ext
  ext i j : 1
  change (phase _ b ρ).m i j = (bitPinch b ρ).m i j
  simp only [phase_entries, bitPinch, pinching_entries, labels_eq, bool_nat_inj]
  by_cases e : b i = b j <;> simp [e]

theorem erase_entries [Nonempty A] (bs : List (A → Bool)) (ρ : MState A) (i j : A) :
    (eraseBits bs ρ).m i j = if ∀ b ∈ bs, b i = b j then ρ.m i j else 0 := by
  classical
  induction bs with
  | nil => simp [eraseBits]
  | cons b bs ih =>
    simp only [eraseBits,bitPinch,pinching_entries,labels_eq, bool_nat_inj,
      ih, List.forall_mem_cons]
    by_cases e : b i = b j <;> simp [e]

/-- Erasing each memory bit coincides with pinching the complete memory
record, while preserving every reference index within each block. -/
theorem every_bit [Nonempty R] (n : ℕ) (ρ : MState (R × (Fin n → Bool))) :
    eraseBits (List.ofFn fun k : Fin n => fun z : R × (Fin n → Bool) => z.2 k) ρ =
      pinching_map (MState.ofClassical (fullLabel (R := R) (A := Fin n → Bool))) ρ := by
  classical
  apply MState.ext
  apply HermitianMat.ext
  ext u v : 1
  change (eraseBits _ ρ).m u v =
    (pinching_map (MState.ofClassical (fullLabel (R := R) (A := Fin n → Bool))) ρ).m u v
  simp only [erase_entries, pinching_entries, same_record]
  have agree : (∀ b ∈ (List.ofFn fun k : Fin n => fun z : R × (Fin n → Bool) => z.2 k),
       b u = b v) ↔ u.2 = v.2 := by
    constructor
    · intro h
      funext k
      exact h _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    · intro h b hb
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
      exact congrFun h k
  simp only [agree]

open scoped Kronecker in
theorem full_blocks [Nonempty R] [Nonempty A] (ρ : MState (R × A)) :
    (pinching_map (MState.ofClassical (fullLabel (R := R) (A := A))) ρ).m =
      ∑ j : A, (block ρ j) ⊗ₖ (basisState j).m := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [pinching_entries,same_record,Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply, basis_entry]
  by_cases h : x=y
  · subst y
    simp [block,Matrix.submatrix,Finset.sum_ite_eq', mul_ite]
  · simp [h]

open scoped Kronecker in
/-- A concrete separable comparison state for every decoder. Its left
    factors include the probabilities; the right factors are normalized. -/
theorem decoded_product_sum [Nonempty R] [Nonempty A]
    (ρ : MState (R × A)) (Λ : CPTPMap A B) :
    (((CPTPMap.id (dIn := R)).prod Λ) (pinching_map (MState.ofClassical (fullLabel (R := R) (A := A))) ρ)).m =
        ∑ j : A, (block ρ j) ⊗ₖ (Λ (basisState j)).m ∧
      ∀ j, (block ρ j).PosSemidef := by
  constructor
  · rw [CPTPMap.mat_coe_eq_apply_mat, full_blocks, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change MatrixMap.kron _ _ ((block ρ j) ⊗ₖ (basisState j).m) = _
    rw [MatrixMap.kron_map_of_kron_state]
    rfl
  · exact fun j => ρ.psd.submatrix (fun i => (i,j))

/-- Every positive block is its trace times a state. A zero-trace
block contributes weight zero and may use the uniform state. -/
private theorem normalize_block [Nonempty R] (H : HermitianMat R ℂ) (pos : 0 ≤ H) :
    ∃ τ : MState R, H = H.trace • τ.M := by
  by_cases h : H = 0
  · exact ⟨MState.uniform, by simp [h]⟩
  · have ht : 0 < H.trace := HermitianMat.trace_pos (lt_of_le_of_ne pos (Ne.symm h))
    let τ : MState R := ⟨H.trace⁻¹ • H, smul_nonneg (inv_nonneg.mpr ht.le) pos,
      by simp [HermitianMat.trace_smul, ht.ne']⟩
    exact ⟨τ, by change H = H.trace • (H.trace⁻¹ • H); rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩

open scoped Kronecker in
/-- The actual output on a fully pinched input is a finite probability
mixture of normalized reference states and decoded basis states. -/
theorem decoded_ensemble [Nonempty R] [Nonempty A] (ρ : MState (R × A)) (Λ : CPTPMap A B) :
    ∃ (w : ProbDistribution A) (τ : A → MState R),
      (((CPTPMap.id (dIn := R)).prod Λ) (pinching_map (MState.ofClassical (fullLabel (R := R) (A := A))) ρ)).m =
        ∑ j : A, (w j : ℝ) • ((τ j).m ⊗ₖ (Λ (basisState j)).m) := by
  classical
  obtain ⟨decomp,hpos⟩ := decoded_product_sum ρ Λ
  let H (j : A) : HermitianMat R ℂ := ⟨block ρ j, (hpos j).isHermitian⟩
  have pos (j : A) : 0 ≤ H j := HermitianMat.zero_le_iff.mpr (hpos j)
  choose τ eq using fun j => normalize_block (H j) (pos j)
  have total : ∑ j, (H j).trace = 1 := by
    have t := congrArg Complex.re ρ.tr'
    change ∑ j : A, (block ρ j).trace.re = 1
    simpa only [block, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type_right, Complex.re_sum, Complex.one_re] using t
  let w := ProbDistribution.mk' (fun j => (H j).trace) (fun j => HermitianMat.trace_nonneg (pos j)) total
  refine ⟨w, τ, decomp.trans ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  have mat := congrArg HermitianMat.mat (eq j)
  change block ρ j = (H j).trace • (τ j).m at mat
  rw [mat, Matrix.smul_kronecker]
  rfl

/-- The ordinary phase-noise channel commutes with pinching any record of
    the joint basis, including a record that ignores the reference index. -/
theorem commute_phase (r : ProbDistribution A) (p : Prob) (b : A → Bool) (ρ : MState A) :
    phase p b (pinching_map (MState.ofClassical r) ρ) =
      pinching_map (MState.ofClassical r) (phase p b ρ) := by
  ext i j
  change (phase p b (pinching_map (MState.ofClassical r) ρ)).m i j =
    (pinching_map (MState.ofClassical r) (phase p b ρ)).m i j
  rw [phase_entries, pinching_entries, pinching_entries, phase_entries]
  split <;> simp

/-- The observable coherence is exactly relative entropy to the pinched state. -/
theorem coherence_cost (ρ σ : MState A) :
    (qRelativeEnt ρ (pinching_map σ ρ)).toEReal =
      ((Sᵥₙ (pinching_map σ ρ) - Sᵥₙ ρ : ℝ) : EReal) := by
  rw [qRelativeEnt_ker (pinching_map_ker_le ρ σ), inner_sub_right,
    show (pinching_map σ ρ).M.log = (pinching_map σ ρ).M.cfc Real.log from rfl,
    inner_cfc_pinching, ← HermitianMat.log]
  simp only [Sᵥₙ_eq_neg_trace_log]
  congr 1
  rw [real_inner_comm ρ.M, real_inner_comm (pinching_map σ ρ).M]
  ring


end QuantumMemory

/-- info: 'QuantumMemory.pinching_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.pinching_entries

/-- info: 'QuantumMemory.every_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.every_bit

/-- info: 'QuantumMemory.decoded_ensemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.decoded_ensemble

/-- info: 'QuantumMemory.coherence_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.coherence_cost

/-- info: 'QuantumMemory.commute_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.commute_phase
