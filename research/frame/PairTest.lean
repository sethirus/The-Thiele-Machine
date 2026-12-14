import ThieleBook.SealedMemory
import Spill

/- Link the sign test of 91d to the phase channel, controllers and Bell
   measurement used by 91b. The transposed table need not be a state. -/
noncomputable section
open scoped RealInnerProductSpace Matrix ComplexOrder MatrixMap
open QuantumMemory SealedMemory Spill

namespace PairTest
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] [DecidableEq B]

def pt (ρ : MState (R × A)) : H (R × A) :=
  ⟨Matrix.of fun i j => ρ.m (j.1,i.2) (i.1,j.2), by
    apply Matrix.IsHermitian.ext
    intro i j
    exact ρ.psd.1.apply _ _⟩

theorem pt_one (ρ : MState (R × A)) : (pt ρ).trace = 1 := by
  rw [HermitianMat.trace_eq_one_iff]
  exact ρ.tr'

theorem pairing (ρ σ : MState (R × A)) : ⟪pt ρ, pt σ⟫ = ⟪ρ.M, σ.M⟫ := by
  simp only [HermitianMat.inner_eq_re_trace, MState.mat_M, pt, HermitianMat.mat_mk,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  congr 1
  calc
    _ = ∑ r : R, ∑ s : R, ∑ i : A, ∑ j : A, ρ.m (s,i) (r,j) * σ.m (r,j) (s,i) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm

omit [DecidableEq B] in
def transfer (Λ : CPTPMap A B) : Transfer A B where
  act := (Λ.toPTPMap : H A →ₗ[ℝ] H B)
  pos _ := Λ.toPTPMap.pos_Hermitian
  keep X := by
    apply (show Function.Injective (algebraMap ℝ ℂ) from Complex.ofReal_injective)
    rw [HermitianMat.trace_eq_trace, HermitianMat.trace_eq_trace]
    exact Λ.TP X.mat

theorem channel (Λ : CPTPMap A B) (ρ : MState (R × A)) :
    (transfer ((CPTPMap.id (dIn := R)).prod Λ)).act (pt ρ) =
      pt (((CPTPMap.id (dIn := R)).prod Λ) ρ) := by
  apply HermitianMat.ext
  ext ⟨r,x⟩ ⟨s,y⟩
  change ((CPTPMap.id (dIn := R)).map ⊗ₖₘ Λ.map) (pt ρ).mat (r,x) (s,y) =
    ((CPTPMap.id (dIn := R)).map ⊗ₖₘ Λ.map) ρ.m (s,x) (r,y)
  rw [MatrixMap.kron_def, MatrixMap.kron_def]
  simp [CPTPMap.id_map, Matrix.single_apply, ite_and, Finset.sum_ite_eq', pt]
  rfl

theorem local_loss (Λ : CPTPMap A B) (ρ : MState (R × A)) :
    (pt (((CPTPMap.id (dIn := R)).prod Λ) ρ))⁻.trace ≤ (pt ρ)⁻.trace := by
  rw [← channel]
  exact Spill.monotone _ _


abbrev Wire (n : ℕ) := Fin n → Bool
def fair : Prob := ⟨1/2, by constructor <;> norm_num⟩

theorem fair_erase [Nonempty R] {n : ℕ} (l : List (Fin n)) (ρ : MState (R × Wire n)) :
    TickBudget.noisy (noise fair) l ρ = TickBudget.erased erase l ρ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [TickBudget.noisy, TickBudget.erased, ih]
    exact half_phase _ _

/-- On a fully washed memory, transposing only the reference has the same
    effect as ordinary transpose. This fails on an unwashed Bell pair. -/
theorem wash [Nonempty R] {n : ℕ} (ρ : MState (R × Wire n)) :
    0 ≤ (transfer ((CPTPMap.id (dIn := R)).prod
      (boxNoise fair (List.finRange n)))).act (pt ρ) := by
  rw [channel, joint_noise, fair_erase, erased_all, HermitianMat.zero_le_iff]
  let r := fullLabel (R := R) (A := Wire n)
  let σ := pinching_map (MState.ofClassical r) ρ
  have eq (i j : R × Wire n) : r i = r j ↔ i.2 = j.2 := by
    rw [show r = fullLabel by rfl, fullLabel, labels_eq]
    constructor
    · intro h
      exact (Fintype.equivFin (Wire n)).injective (Fin.ext h)
    · exact fun e => congrArg (fun a => ((Fintype.equivFin (Wire n) a : Fin _) : ℕ)) e
  have e : (pt σ).mat = σ.m.transpose := by
    ext ⟨u,x⟩ ⟨v,y⟩
    change σ.m (v,x) (u,y) = σ.m (v,y) (u,x)
    by_cases h : x = y
    · rw [h]
    · simp only [σ, pinching_entries, eq, h, Ne.symm h, if_false]
  change (pt σ).mat.PosSemidef
  rw [e]
  exact σ.psd.transpose

variable [Nonempty R]

def bell (R : Type*) [Fintype R] [DecidableEq R] [Nonempty R] :=
  pt (MState.pure (pairs R))

theorem swap (two : Fintype.card R = 2) (x y : R × R) :
    (bell R).mat x y = if x.swap = y then (1/2 : ℂ) else 0 := by
  change (MState.pure (pairs R)).m (y.1,x.2) (x.1,y.2) = _
  rw [MState.pure_apply]
  change ((if y.1 = x.2 then _ else 0) * (starRingEnd ℂ) (if x.1 = y.2 then _ else 0)) = _
  have eq : (x.swap = y) ↔ (y.1 = x.2 ∧ x.1 = y.2) := by
    rw [Prod.ext_iff]
    simp [eq_comm]
  simp only [eq]
  by_cases h : y.1 = x.2 <;> by_cases h' : x.1 = y.2 <;>
    simp only [h, h', and_true, and_false, if_true, if_false, zero_mul, mul_zero, map_zero,
      Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), two]
  norm_num

theorem square (two : Fintype.card R = 2) :
    (bell R).mat * (bell R).mat = (1/4 : ℝ) • (1 : Matrix (R × R) (R × R) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, swap two, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Prod.swap_swap, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : x = y <;> norm_num [h, Complex.real_smul]

/-- Half the identity minus the transposed Bell projector is a projection.
    This supplies both order bounds without assuming a basis for the output. -/
def anti (R : Type*) [Fintype R] [DecidableEq R] [Nonempty R] :=
  (1/2 : ℝ) • (1 : H (R × R)) - bell R

theorem proj (two : Fintype.card R = 2) :
    (anti R).mat * (anti R).mat = (anti R).mat := by
  rw [anti, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, square two,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  module

theorem proj_bounds {P : H A} (e : P.mat * P.mat = P.mat) :
    0 ≤ P ∧ 0 ≤ 1-P := by
  have positive (X : H A) (h : X.mat * X.mat = X.mat) : 0 ≤ X := by
    have pos := Matrix.posSemidef_conjTranspose_mul_self X.mat
    rw [X.H.eq, h] at pos
    exact HermitianMat.zero_le_iff.mpr pos
  refine ⟨positive P e, positive _ ?_⟩
  rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, e, sub_self, sub_zero]

theorem limits (two : Fintype.card R = 2) :
    bell R ≤ (1/2 : ℝ) • (1 : H (R × R)) ∧
    -(1/2 : ℝ) • (1 : H (R × R)) ≤ bell R := by
  obtain ⟨u,v⟩ := proj_bounds (proj two)
  refine ⟨sub_nonneg.mp u, sub_nonneg.mp ?_⟩
  rw [show bell R - -(1/2 : ℝ) • (1 : H (R × R)) = 1-anti R by unfold anti; module]
  exact v

theorem score (two : Fintype.card R = 2) (σ : MState (R × R)) {δ : ℝ}
    (h : 1/2+δ ≤ ((targetRead (pairs R)).measure σ true : ℝ)) :
    δ ≤ (pt σ)⁻.trace := by
  apply Spill.advantage _ _ (pt_one σ) (limits two).1 (limits two).2
  rw [bell, pairing, real_inner_comm]
  rwa [target_probability, MState.exp_val] at h

theorem starting (two : Fintype.card R = 2) : (bell R)⁻.trace = 1/2 := by
  have tr : (bell R).trace = 1 := pt_one _
  have at1 : (anti R).trace = 1 := by
    rw [anti, HermitianMat.trace_sub, HermitianMat.trace_smul, HermitianMat.trace_one,
        Fintype.card_prod, two, tr]
    norm_num
  apply le_antisymm
  · obtain ⟨a,b⟩ := proj_bounds (proj two)
    obtain ⟨c,d⟩ := effects (bell R)
    have i := HermitianMat.inner_ge_zero b c
    have j := HermitianMat.inner_ge_zero a d
    rw [inner_sub_right, HermitianMat.inner_one, at1] at j
    rw [anti, inner_sub_left, real_inner_smul_left, negative] at j
    rw [inner_sub_left, anti, inner_sub_left, real_inner_smul_left, negative] at i
    linarith
  · apply Spill.advantage _ _ tr (limits two).1 (limits two).2
    rw [bell, pairing, HermitianMat.inner_eq_re_trace, MState.mat_M, MState.pure_mul_self]
    change (1:ℝ)/2 + 1/2 ≤ RCLike.re (MState.pure (pairs R)).m.trace
    rw [MState.tr']
    norm_num

abbrev Safe := Wire 1

theorem safe_two : Fintype.card Safe = 2 := by simp [Safe, Wire]

variable {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
  (ρ : MState (Safe × Wire n)) (Λ : CPTPMap (Wire n) Safe)

def mass (j : ℕ) := (pt (run p Φ ρ j))⁻.trace

def readout (t : ℕ) : ℝ :=
  (targetRead (pairs Safe)).measure
    (((CPTPMap.id (dIn := Safe)).prod Λ) (run p Φ ρ t)) true

set_option maxRecDepth 4096 in
theorem stays {δ : ℝ} {j t : ℕ} (before : j ≤ t)
    (ok : 1/2 + δ ≤ readout p Φ ρ Λ t) :
    δ ≤ mass p Φ ρ j := by
  unfold readout at ok
  have result := score safe_two (((CPTPMap.id (dIn := Safe)).prod Λ) (run p Φ ρ t)) ok
  have step := local_loss (R := Safe) Λ (run p Φ ρ t)
  have h : δ ≤ (pt (run p Φ ρ t))⁻.trace := le_trans result step
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le before
  rw [run_add] at h
  exact le_trans h (local_loss (later p Φ j m) (run p Φ ρ j))

def layer (n : ℕ) (p : Prob) :=
  transfer ((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n)))

/-- The same test at the same tick on two different channels. We assume
    the two truncation inequalities and the total discarded trace bound.
    The fixed score at the end supplies the sign mass required at tick j. -/
theorem two_readings {δ : ℝ} {t j : ℕ} (before : j < t)
    (ok : 1/2 + δ ≤ readout p Φ ρ Λ t)
    (U V : H (Safe × Wire n))
    (u : U ≤ (pt (run p Φ ρ j))⁺) (v : V ≤ (pt (run p Φ ρ j))⁻)
    (lost : ((pt (run p Φ ρ j))⁺ - U).trace + ((pt (run p Φ ρ j))⁻ - V).trace ≤ δ/2) :
    let P := test (pt (noisyRun p Φ ρ j))
    δ/2 ≤ wrong (layer n fair) P U V ∧
    wrong (layer n p) P U V ≤ mass p Φ ρ j - mass p Φ ρ (j+1) := by
  have e := retained (layer n p) (layer n fair) (pt (run p Φ ρ j)) U V
    (stays p Φ ρ Λ before.le ok) (wash _) u v lost
  have eq : (layer n p).act (pt (run p Φ ρ j)) = pt (noisyRun p Φ ρ j) := by
    rw [layer, channel, joint_noise]
    rfl
  dsimp only at e ⊢
  rw [eq] at e
  refine ⟨e.1, e.2.trans (sub_le_sub_left ?_ _)⟩
  rw [mass, run_succ]
  exact local_loss _ _

theorem budget (enc : CPTPMap Safe (Wire n)) (t : ℕ) :
    let init := ((CPTPMap.id (dIn := Safe)).prod enc) (MState.pure (pairs Safe))
    mass p Φ init 0 - mass p Φ init t ≤ 1/2 := by
  intro init
  have h : mass p Φ init 0 ≤ (bell Safe)⁻.trace :=
    local_loss enc (MState.pure (pairs Safe))
  rw [starting safe_two] at h
  have nonneg : 0 ≤ mass p Φ init t := by
    rw [mass, ← HermitianMat.inner_one]
    exact HermitianMat.inner_ge_zero (HermitianMat.negPart_nonneg _) (by exact zero_le_one)
  linarith
#print axioms pt_one
#print axioms pairing
#print axioms channel
#print axioms local_loss
#print axioms fair_erase
#print axioms wash
#print axioms swap
#print axioms square
#print axioms proj
#print axioms proj_bounds
#print axioms limits
#print axioms score
#print axioms starting
#print axioms safe_two
#print axioms stays
#print axioms two_readings
#print axioms budget
end PairTest
