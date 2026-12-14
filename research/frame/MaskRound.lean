import MaskCap

/- Each particular error followed by the decoder is a possible
   decoder one step earlier. No measurement of the error is used. -/
noncomputable section
open scoped Matrix MatrixMap Kronecker RealInnerProductSpace
open Majority PairTest Finset SealedMemory WidthTest
namespace MaskRound
variable {n : ℕ} {c s : ℝ}

def diag (m : Word n) : Matrix (Wire n) (Wire n) ℂ :=
  Matrix.diagonal fun i => (Vote.phase m i : ℂ)

theorem square (m : Word n) : (diag m)ᴴ * diag m = 1 := by
  rw [diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have e (x : Wire n) : Vote.phase m x * Vote.phase m x = 1 := by
    unfold Vote.phase
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    unfold Vote.sign
    split <;> norm_num
  ext i j
  by_cases h : i = j <;> simp [h,Matrix.one_apply,← Complex.ofReal_mul,e]

def flip (m : Word n) := Bank.iso _ (square m)

theorem joint (m : Word n) :
    (CPTPMap.id (dIn := Safe)).prod (flip m) = Bank.iso _ (gram m) := by
  have e : ((1 : Matrix Safe Safe ℂ) ⊗ₖ diag m) = Z m := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases u : i = k <;> by_cases v : j = l <;>
      simp [Matrix.kroneckerMap_apply, Z, diag, u,v]
  apply CPTPMap.ext
  change MatrixMap.id Safe ℂ ⊗ₖₘ MatrixMap.conj (diag m) = MatrixMap.conj (Z m)
  rw [← MatrixMap.congruence_one_eq_id, MatrixMap.conj_kron, e]

variable (x : MState (Space n)) (D : CPTPMap (Wire n) Safe)

def get (V : CPTPMap (Wire n) (Wire n)) :=
  Round.score D (((CPTPMap.id (dIn := Safe)).prod V) x)

theorem innerScore (V : CPTPMap (Wire n) (Wire n)) :
    get x D V = ⟪(transfer ((CPTPMap.id (dIn := Safe)).prod D)).act
      ((transfer ((CPTPMap.id (dIn := Safe)).prod V)).act (pt x)), bell Safe⟫ := by
  rw [channel,channel,bell,PairTest.pairing,get,Round.score,QuantumMemory.target_probability,
    MState.exp_val]

theorem total (p : Prob) :
    get x D (boxNoise p (List.finRange n)) =
      ∑ m : Word n, weight p m * get x D (flip m) := by
  simp only [innerScore,joint]
  rw [← show layer n p = transfer ((CPTPMap.id (dIn := Safe)).prod
    (boxNoise p (List.finRange n))) from rfl,expand,Mask.all]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,mask]

set_option maxRecDepth 4096 in
theorem washed : get x D (boxNoise fair (List.finRange n)) ≤ 1/2 := by
  let u := ((CPTPMap.id (dIn := Safe)).prod (boxNoise fair (List.finRange n))) x
  have a : 0 ≤ pt u := by simpa only [channel] using wash x
  let y := ((CPTPMap.id (dIn := Safe)).prod D) u
  have b : 0 ≤ pt y := by
    unfold y
    rw [← channel]
    exact (transfer _).pos _ a
  have h := HermitianMat.inner_ge_zero b (sub_nonneg.mpr (limits safe_two).1)
  rw [inner_sub_right,real_inner_smul_right,HermitianMat.inner_one,pt_one,
    bell,PairTest.pairing] at h
  unfold get Round.score
  rw [QuantumMemory.target_probability,MState.exp_val]
  change ⟪y.M,(MState.pure (pairs Safe)).M⟫ ≤ 1/2
  linarith only [h]

def Cap (x : MState (Space n)) (c : ℝ) := ∀ D, Round.score D x ≤ c

set_option maxRecDepth 4096 in
theorem nextLayer (p : Prob) (hs : 0 ≤ s) (bound : Cap x c) :
    get x D (boxNoise p (List.finRange n)) ≤ s/2 + (1-MaskCap.common p s n)*c := by
  rw [total]
  apply MaskCap.compare (p := p) hs (fun m => get x D (flip m))
  · intro m
    unfold get Round.score
    exact ⟨(QuantumMemory.targetRead (pairs Safe) |>.measure _ true).2.1, by
      rw [← CPTPMap.compose_eq,← SealedMemory.prod_comp]
      exact bound (D ∘ₘ flip m)⟩
  · rw [← show (fair:ℝ) = 1/2 from rfl,← total]
    exact washed _ _

#print axioms square
#print axioms joint
#print axioms innerScore
#print axioms total
#print axioms washed
#print axioms nextLayer
end MaskRound
