import PairTest

/- Two retained parts share one label bit, untouched by the noise.
   One binary test then scores the two ways of mistaking a sign. -/
noncomputable section
open scoped RealInnerProductSpace Matrix ComplexOrder MatrixMap
open QuantumMemory SealedMemory Spill PairTest
namespace Labels
variable {R A : Type*} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

def put (b : Bool) : Matrix ((Bool × R) × A) (R × A) ℂ :=
  Matrix.of fun i j => if i.1.1 = b ∧ (i.1.2,i.2) = j then 1 else 0

def block (U V : H (R × A)) :=
  U.conj (put true) + V.conj (put false)

theorem pos {U V : H (R × A)} (u : 0 ≤ U) (v : 0 ≤ V) : 0 ≤ block U V :=
  add_nonneg (HermitianMat.conj_nonneg _ u) (HermitianMat.conj_nonneg _ v)

theorem entries (U V : H (R × A)) (b c : Bool) (r s : R) (i j : A) :
    (block U V).mat ((b,r),i) ((c,s),j) =
    if b = c then (if b then U else V).mat (r,i) (s,j) else 0 := by
  simp only [block, HermitianMat.mat_add, HermitianMat.conj_apply_mat, Matrix.add_apply]
  cases b <;> cases c <;> simp [put, Matrix.mul_apply, ite_mul, mul_ite]

theorem coeff (U V : H (R × A)) (b c : Bool) (r s : R) (i j : A) :
    block U V ((b,r),i) ((c,s),j) =
    if b = c then (if b then U else V) (r,i) (s,j) else 0 :=
  entries U V b c r s i j

theorem weight (U V : H (R × A)) : (block U V).trace = U.trace + V.trace := by
  simp [HermitianMat.trace_eq_re_trace, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
    coeff]

theorem state {U V : H (R × A)} (u : 0 ≤ U) (v : 0 ≤ V)
    (hw : 0 < U.trace + V.trace) :
    ∃ J : MState ((Bool × R) × A), (U.trace + V.trace) • J.M = block U V := by
  refine ⟨⟨(U.trace + V.trace)⁻¹ • block U V, smul_nonneg (by positivity) (pos u v), ?_⟩, ?_⟩
  · rw [HermitianMat.trace_smul, weight, inv_mul_cancel₀ hw.ne']
  · exact smul_inv_smul₀ hw.ne' _

theorem pairing (U V P Q : H (R × A)) :
    ⟪block U V, block P Q⟫ = ⟪U, P⟫ + ⟪V, Q⟫ := by
  simp [HermitianMat.inner_eq_re_trace, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fintype.sum_prod_type, coeff]

theorem unit (P : H (R × A)) : block P (1-P) + block (1-P) P = 1 := by
  apply HermitianMat.ext
  ext ⟨⟨b,r⟩,i⟩ ⟨⟨c,s⟩,j⟩
  simp only [HermitianMat.mat_add, Matrix.add_apply, entries, HermitianMat.mat_one]
  cases b <;> cases c <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
    HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_apply] <;> simp [Matrix.one_apply]

def observe {P : H (R × A)} (h : 0 ≤ P) (h' : 0 ≤ 1-P) : POVM Bool ((Bool × R) × A) where
  mats b := if b then block P (1-P) else block (1-P) P
  nonneg b := by cases b; exact pos h' h; exact pos h h'
  normalized := by rw [Fintype.sum_bool]; exact unit P

def act (R : Type*) [Fintype R] [DecidableEq R] (Λ : CPTPMap A A) :=
  transfer ((CPTPMap.id (dIn := R)).prod Λ)

theorem cell (Λ : CPTPMap A A) (X : H (R × A)) (r s : R) (i j : A) :
    (act R Λ).act X (r,i) (s,j) =
      ∑ a, ∑ b, Λ.map (Matrix.single a b 1) i j * X (r,a) (s,b) := by
  change ((CPTPMap.id (dIn := R)).map ⊗ₖₘ Λ.map) X.mat (r,i) (s,j) = _
  rw [MatrixMap.kron_def]
  simp [CPTPMap.id_map, Matrix.single_apply, ite_and, Finset.sum_ite_eq']

theorem through (Λ : CPTPMap A A) (U V : H (R × A)) :
    (act (Bool × R) Λ).act (block U V) = block ((act R Λ).act U) ((act R Λ).act V) := by
  apply HermitianMat.ext
  ext ⟨⟨b,r⟩,i⟩ ⟨⟨c,s⟩,j⟩
  cases b <;> cases c <;> simp [cell, coeff]

theorem same {U V P : H (R × A)} (h : 0 ≤ P) (h' : 0 ≤ 1-P)
    {J : MState ((Bool × R) × A)} {w : ℝ} (s : w • J.M = block U V) (Λ : CPTPMap A A) :
    wrong (act R Λ) P U V =
      w * ((observe h h').measure (((CPTPMap.id (dIn := Bool × R)).prod Λ) J) true : ℝ) := by
  change _ = w * ⟪block P (1-P), (act (Bool × R) Λ).act J.M⟫
  rw [real_inner_comm, ← real_inner_smul_left, ← map_smul, s, through, pairing]
  rfl
#print axioms pos
#print axioms entries
#print axioms weight
#print axioms state
#print axioms pairing
#print axioms unit
#print axioms cell
#print axioms through
#print axioms same
end Labels
