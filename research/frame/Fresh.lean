import Margin
import Labels

noncomputable section
open scoped Matrix MatrixMap ComplexOrder
open HermitianMat Spill Margin QuantumMemory PairTest
namespace Fresh
variable {R B A : Type*} [Fintype R] [Fintype B] [Fintype A]
    [DecidableEq R] [DecidableEq B] [DecidableEq A]

def add (A : Type*) [Fintype A] [DecidableEq A] (z : MState B) : CPTPMap A (A × B) where
  toFun M := Matrix.kroneckerMap (fun x y => x*y) M z.m
  map_add' := by simp [Matrix.add_kronecker]
  map_smul' := by simp [Matrix.smul_kronecker]
  cp := MatrixMap.kron_kronecker_const z.psd
  TP := by intro; simp [Matrix.trace_kronecker]

def pour (R A : Type*) [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]
    (z : MState B) : CPTPMap (R × A) (B × A) :=
  CPTPMap.SWAP ∘ₘ (add A z ∘ₘ CPTPMap.traceLeft)

theorem apply (z : MState B) (x : MState (R × A)) (i j : B × A) :
    (pour R A z x).m i j = (∑ r, x.m (r,i.2) (r,j.2)) * z.m i.1 j.1 := by
  rw [pour, CPTPMap.compose_eq, CPTPMap.compose_eq, CPTPMap.SWAP_eq_MState_SWAP,
      CPTPMap.traceLeft_eq_MState_traceLeft]
  rfl

variable [Nonempty A] [Nonempty R] [Nonempty B]
def soap (R A : Type*) [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]
    [DecidableEq R] [DecidableEq A] :=
  MState.ofClassical (fullLabel (R := R) (A := A))

theorem wash (x : MState (R × A)) (i j : R × A) :
    (pinching_map (soap R A) x).m i j = if i.2 = j.2 then x.m i j else 0 := by
  simp [soap, pinching_entries, fullLabel, labels_eq, Fin.val_inj]

theorem comm (z : MState B) (x : MState (R × A)) :
    pour R A z (pinching_map (soap R A) x) = pinching_map (soap B A) (pour R A z x) := by
  apply MState.ext
  apply HermitianMat.ext
  ext i j : 1
  change (pour R A z _).m i j = (pinching_map (soap B A) (pour R A z x)).m i j
  simp only [wash, apply]
  by_cases e : i.2 = j.2 <;> simp [e]

theorem less (z : MState B) (x : MState (R × A)) :
    Sᵥₙ (pinching_map (soap B A) (pour R A z x)) - Sᵥₙ (pour R A z x) ≤
    Sᵥₙ (pinching_map (soap R A) x) - Sᵥₙ x :=
  coherence_after_channel _ _ _ _ (comm z x)

omit [Nonempty A] in
theorem fair (x : MState (Safe × A)) :
    (4:ℝ) • (pour Safe A (MState.uniform (d := Bool × Safe)) x).M =
      Labels.block (W x) (W x) := by
  apply HermitianMat.ext
  ext ⟨⟨b,i⟩,s⟩ ⟨⟨c,j⟩,t⟩ : 1
  rw [mat_smul, Matrix.smul_apply, MState.mat_M, apply, Labels.entries]
  have e : Fintype.card (Bool × Safe) = 4 := by rw [Fintype.card_prod,safe_two]; rfl
  have u : (MState.uniform (d := Bool × Safe)).m (b,i) (c,j) =
      if (b,i) = (c,j) then (1/4 : ℂ) else 0 := by
    change Matrix.diagonal (fun _ => ((1 / (Fintype.card (Bool × Safe) : ℝ) : ℝ) : ℂ)) (b,i) (c,j) = _
    simp [Matrix.diagonal_apply, e]
  rw [u]
  change _ = if b = c then (if b then (1 : H Safe) ⊗ₖ x.M.traceLeft else (1 : H Safe) ⊗ₖ x.M.traceLeft).mat _ _ else 0
  simp only [ite_self, kronecker_mat, traceLeft_mat, MState.mat_M, mat_one, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.traceLeft, Matrix.of_apply, Complex.real_smul]
  by_cases q : b = c <;> by_cases r : i = j <;> simp [q,r]; ring
#print axioms apply
#print axioms wash
#print axioms comm
#print axioms less
#print axioms fair
end Fresh
