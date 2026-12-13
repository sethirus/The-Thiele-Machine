import ThieleBook.QuantumMemory
import ThieleBook.TickBudget

/-!
# The sealed quantum memory, joined in Lean

Row 91b. The safe holds `k` bits, the box holds `n` bits. A tick applies the
phase-flip channel with chance `p` to every box bit; between ticks the box
applies any unital channel; after `T` ticks a channel on the box returns `k`
bits, and the `k` returned pairs are tested against the matching-strings
target. This file builds that run from the Lean channels of
`QuantumMemory`, and proves the lifetime and `k`-pair bounds for it.

The single-site estimate of the dial (Coq `single_site_entropy`) enters as the
hypothesis `SingleSiteDial`. Every other step is proved here: the commutation
and data-processing laws at each site, the tensorization over the box, the
fixed top landing, entropy growth under the controls, the identification of
the rest of the run as a decoder on the box, the separable comparison and its
score at most `2⁻ᵏ`, the binary readout costs and the tick count.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix ComplexOrder Kronecker
open QuantumMemory
open scoped MatrixMap

namespace SealedMemory

variable {R A B C : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-! ## Laws at a single site -/

private theorem bool_nat (x y : Bool) : x.toNat = y.toNat ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Erasing a bit after its phase noise is the same as erasing it. -/
theorem pinch_after_phase [Nonempty A] (p : Prob) (b : A → Bool) (ρ : MState A) :
    bitPinch b (phase p b ρ) = bitPinch b ρ := by
  apply MState.ext
  apply HermitianMat.ext
  ext i j : 1
  change (bitPinch b (phase p b ρ)).m i j = (bitPinch b ρ).m i j
  simp only [bitPinch, pinching_entries, labels_eq, bool_nat, phase_entries]
  by_cases e : b i = b j <;> simp [e]

/-- Erasing any bit commutes with the phase noise of any bit. -/
theorem pinch_phase_comm [Nonempty A] (p : Prob) (b b' : A → Bool) (ρ : MState A) :
    bitPinch b' (phase p b ρ) = phase p b (bitPinch b' ρ) :=
  (commute_phase _ p b ρ).symm

theorem phase_map_entries (p : Prob) (b : A → Bool) (X : Matrix A A ℂ) (i j : A) :
    (phase p b).map X i j = (if b i = b j then 1 else ((1 - 2*(p:ℝ) : ℝ) : ℂ)) * X i j := by
  change (MatrixMap.of_kraus (PhaseKraus.kraus p b) (PhaseKraus.kraus p b) X) i j = _
  simpa only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] using
    PhaseKraus.entries p b X i j

/-- Phase noise on a box bit is the box channel tensored with the identity
    on the safe. -/
theorem phase_local (p : Prob) (b : A → Bool) :
    (CPTPMap.id (dIn := R)).prod (phase p b) = phase p (fun z : R × A => b z.2) := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  change ((CPTPMap.id (dIn := R)).map ⊗ₖₘ (phase p b).map) X (r₁, a₁) (r₂, a₂) =
    (phase p (fun z : R × A => b z.2)).map X (r₁, a₁) (r₂, a₂)
  rw [MatrixMap.kron_def, phase_map_entries]
  simp only [CPTPMap.id_map, LinearMap.id_apply, phase_map_entries, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq', mul_comm]

omit [DecidableEq C] in
theorem prod_comp (Φ : CPTPMap B C) (Ψ : CPTPMap A B) :
    (CPTPMap.id (dIn := R)).prod (Φ ∘ₘ Ψ) =
      ((CPTPMap.id (dIn := R)).prod Φ) ∘ₘ ((CPTPMap.id (dIn := R)).prod Ψ) := by
  apply CPTPMap.ext
  change (CPTPMap.id (dIn := R)).map ⊗ₖₘ (Φ.map ∘ₗ Ψ.map) =
    ((CPTPMap.id (dIn := R)).map ⊗ₖₘ Φ.map) ∘ₗ ((CPTPMap.id (dIn := R)).map ⊗ₖₘ Ψ.map)
  rw [← MatrixMap.kron_comp_distrib, CPTPMap.id_map, LinearMap.id_comp]

theorem prod_id : (CPTPMap.id (dIn := R)).prod (CPTPMap.id (dIn := A)) = CPTPMap.id := by
  apply CPTPMap.ext
  change (CPTPMap.id (dIn := R)).map ⊗ₖₘ (CPTPMap.id (dIn := A)).map = (CPTPMap.id).map
  simp only [CPTPMap.id_map]
  exact MatrixMap.kron_id_id

/-! ## The box, its noise and its erasures -/

/-- The phase noise of one tick on the box: every listed bit, independently. -/
def boxNoise (p : Prob) {n : ℕ} : List (Fin n) → CPTPMap (Fin n → Bool) (Fin n → Bool)
  | [] => CPTPMap.id
  | i :: is => phase p (fun a => a i) ∘ₘ boxNoise p is

/-- The site maps used by the layer count, on safe and box together. -/
def erase {n : ℕ} [Nonempty R] (i : Fin n) (x : MState (R × (Fin n → Bool))) :=
  bitPinch (fun z : R × (Fin n → Bool) => z.2 i) x

def noise (p : Prob) {n : ℕ} (i : Fin n) (x : MState (R × (Fin n → Bool))) :=
  phase p (fun z : R × (Fin n → Bool) => z.2 i) x

theorem joint_noise (p : Prob) {n : ℕ} :
    ∀ (l : List (Fin n)) (ρ : MState (R × (Fin n → Bool))),
      ((CPTPMap.id (dIn := R)).prod (boxNoise p l)) ρ = TickBudget.noisy (noise p) l ρ
  | [], ρ => by simp [boxNoise, TickBudget.noisy, prod_id]
  | i :: is, ρ => by
    rw [boxNoise, prod_comp, CPTPMap.compose_eq, joint_noise p is ρ, phase_local]
    rfl

theorem erased_all {n : ℕ} [Nonempty R] (ρ : MState (R × (Fin n → Bool))) :
    TickBudget.erased (erase (R := R)) (List.finRange n) ρ =
      pinching_map (MState.ofClassical (fullLabel (R := R) (A := Fin n → Bool))) ρ := by
  rw [← every_bit, List.ofFn_eq_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i is ih => simp only [TickBudget.erased, List.map_cons, eraseBits, ih]; rfl

/-! ## The separable comparison passes at most `2⁻ᵏ` of the time -/

/-- The target of the pair test: equal amplitude on every matching pair of strings. -/
def pairs (R : Type*) [Fintype R] [DecidableEq R] [Nonempty R] : Ket (R × R) where
  vec z := if z.1 = z.2 then (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ) else 0
  normalized' := by
    have hN : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    have e (x y : R) : ‖(if x = y then (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
        if x = y then ((Fintype.card R : ℝ))⁻¹ else 0 := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hN.le]
      · simp
    rw [Fintype.sum_prod_type]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp

private theorem overlap_le_one (τ ω : MState R) :
    RCLike.re (∑ r, ∑ s, τ.m r s * ω.m r s) ≤ 1 := by
  let ωT : HermitianMat R ℂ := ⟨ω.m.transpose, by
    have := ω.M.H.transpose; rwa [MState.mat_M] at this⟩
  have le : ωT ≤ 1 := by
    rw [HermitianMat.le_iff]
    have h := HermitianMat.le_iff.mp ω.le_one
    rw [HermitianMat.mat_sub, HermitianMat.mat_one, MState.mat_M] at h
    rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_mk]
    simpa [Matrix.transpose_sub, Matrix.transpose_one] using h.transpose
  have h := τ.exp_val_le_one le
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, MState.mat_M, HermitianMat.mat_mk] at h
  simpa [Matrix.trace, Matrix.mul_apply] using h

/-- Any finite mixture of product states passes the `k`-pair test with
    chance at most one over the number of strings. -/
theorem separable_score [Nonempty R] {ι : Type*} [Fintype ι] (σ : MState (R × R))
    (w : ProbDistribution ι) (τ ω : ι → MState R)
    (decomp : σ.m = ∑ j, (w j : ℝ) • ((τ j).m ⊗ₖ (ω j).m)) :
    ((targetRead (pairs R)).measure σ true : ℝ) ≤ 1 / Fintype.card R := by
  have hN : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  let c : ℂ := (((Fintype.card R : ℝ))⁻¹ : ℝ)
  have entry (x y : R × R) : σ.m x y * (MState.pure (pairs R)).M.mat y x =
      (if x.1 = x.2 then 1 else 0) * ((if y.1 = y.2 then 1 else 0) * (c * σ.m x y)) := by
    rw [MState.mat_M, MState.pure_apply]
    change σ.m x y * ((if y.1 = y.2 then _ else 0) *
      (starRingEnd ℂ) (if x.1 = x.2 then _ else 0)) = _
    by_cases hy : y.1 = y.2 <;> by_cases hx : x.1 = x.2 <;> simp only [hx, hy, if_true,
      if_false, mul_zero, zero_mul, map_zero, one_mul, Complex.conj_ofReal]
    simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le]
    ring
  have tr : (σ.m * (MState.pure (pairs R)).M.mat).trace = c * ∑ r, ∑ s, σ.m (r, r) (s, s) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, entry, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, boole_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have each (r s : R) : σ.m (r, r) (s, s) =
      ∑ j, ((w j : ℝ) : ℂ) * ((τ j).m r s * (ω j).m r s) := by
    rw [decomp, Matrix.sum_apply]
    simp [Matrix.kroneckerMap_apply, Complex.real_smul]
  have sum_eq : ∑ r, ∑ s, σ.m (r, r) (s, s) =
      ∑ j, ((w j : ℝ) : ℂ) * ∑ r, ∑ s, (τ j).m r s * (ω j).m r s := by
    simp only [each, Finset.mul_sum]
    calc ∑ r, ∑ s, ∑ j, ((w j : ℝ) : ℂ) * ((τ j).m r s * (ω j).m r s)
        = ∑ r, ∑ j, ∑ s, ((w j : ℝ) : ℂ) * ((τ j).m r s * (ω j).m r s) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have total : ∑ j, (w j : ℝ) = 1 := w.2
  have re_le : RCLike.re (∑ r, ∑ s, σ.m (r, r) (s, s)) ≤ 1 := by
    rw [sum_eq, map_sum]
    calc ∑ j, RCLike.re (((w j : ℝ) : ℂ) * ∑ r, ∑ s, (τ j).m r s * (ω j).m r s)
        = ∑ j, (w j : ℝ) * RCLike.re (∑ r, ∑ s, (τ j).m r s * (ω j).m r s) := by
          simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      _ ≤ ∑ j, (w j : ℝ) * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (overlap_le_one _ _) (w j).2.1
      _ = 1 := by simp [total]
  rw [target_probability, MState.exp_val, HermitianMat.inner_eq_re_trace, MState.mat_M, tr]
  simp only [c, RCLike.re_to_complex, Complex.re_ofReal_mul] at re_le ⊢
  rw [← div_eq_inv_mul, div_le_div_iff_of_pos_right hN]
  exact re_le

/-! ## The run -/

/-- The single-site estimate of the dial (Coq `single_site_entropy`): the
    phase noise on one box bit keeps at most `(1-2p)²` of the entropy a
    complete wash of that bit would add, whatever else rides along. -/
def SingleSiteDial (k n : ℕ) (p : Prob) : Prop :=
  ∀ (i : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
    TickBudget.defect (erase (R := Fin k → Bool)) Sᵥₙ i (noise p i x) ≤
      (1 - 2*(p:ℝ))^2 * TickBudget.defect (erase (R := Fin k → Bool)) Sᵥₙ i x

/-- The coherence: the entropy a complete wash of every box bit would add. -/
def coherence {k n : ℕ} (x : MState ((Fin k → Bool) × (Fin n → Bool))) : ℝ :=
  TickBudget.coherence (erase (R := Fin k → Bool)) Sᵥₙ (List.finRange n) x

/-- One tick on the box: the phase noise on every bit, then the control. -/
def tick {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)) (j : ℕ) :=
  Φ j ∘ₘ boxNoise p (List.finRange n)

/-- The state of safe and box after `j` ticks. -/
def run {k n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
    (ρ₀ : MState ((Fin k → Bool) × (Fin n → Bool))) : ℕ → MState ((Fin k → Bool) × (Fin n → Bool))
  | 0 => ρ₀
  | j+1 => ((CPTPMap.id (dIn := Fin k → Bool)).prod (tick p Φ j)) (run p Φ ρ₀ j)

/-- The `m` ticks after tick `j`. -/
def later {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)) (j : ℕ) :
    ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)
  | 0 => CPTPMap.id
  | m+1 => tick p Φ (j+m) ∘ₘ later p Φ j m

variable {k n : ℕ} {p : Prob} {Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)}
  {ρ₀ : MState ((Fin k → Bool) × (Fin n → Bool))}

theorem run_add (j : ℕ) : ∀ m, run p Φ ρ₀ (j+m) =
    ((CPTPMap.id (dIn := Fin k → Bool)).prod (later p Φ j m)) (run p Φ ρ₀ j)
  | 0 => by simp [later, prod_id]
  | m+1 => by
    rw [← add_assoc, run, run_add j m, later, prod_comp, CPTPMap.compose_eq]

/-- The state right after the noise of tick `j`. -/
def noisyRun (p : Prob) (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
    (ρ₀ : MState ((Fin k → Bool) × (Fin n → Bool))) (j : ℕ) :=
  TickBudget.noisy (noise p) (List.finRange n) (run p Φ ρ₀ j)

theorem run_succ (j : ℕ) : run p Φ ρ₀ (j+1) =
    ((CPTPMap.id (dIn := Fin k → Bool)).prod (Φ j)) (noisyRun p Φ ρ₀ j) := by
  rw [run, tick, prod_comp, CPTPMap.compose_eq, joint_noise]
  rfl

/-- The rest of the run after the noise of tick `j`, including the return,
    is a channel on the box alone. -/
theorem rest_is_decoder (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) (j m : ℕ) :
    ((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ₀ (j+1+m)) =
      ((CPTPMap.id (dIn := Fin k → Bool)).prod (Λ ∘ₘ (later p Φ (j+1) m ∘ₘ Φ j)))
        (noisyRun p Φ ρ₀ j) := by
  rw [run_add, run_succ, prod_comp, prod_comp, CPTPMap.compose_eq, CPTPMap.compose_eq]

/-- At every tick before the return, the readout cost is bounded by the
    coherence left after that tick's noise, against a separable comparison. -/
theorem tick_readout (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) (T j : ℕ) (hj : j < T) :
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ₀ T)) true
    ∃ v : ℝ, v ≤ ((2:ℝ)^k)⁻¹ ∧ v ≤ 1 ∧ (0 < F → 0 < v) ∧
      F * (Real.log F - Real.log v) + (1-F) * (Real.log (1-F) - Real.log (1-v)) ≤
        coherence (noisyRun p Φ ρ₀ j) := by
  intro F
  obtain ⟨m, rfl⟩ : ∃ m, T = j+1+m := ⟨T-(j+1), by omega⟩
  let D := Λ ∘ₘ (later p Φ (j+1) m ∘ₘ Φ j)
  let Γ := (CPTPMap.id (dIn := Fin k → Bool)).prod D
  let π := MState.ofClassical (fullLabel (R := Fin k → Bool) (A := Fin n → Bool))
  let x := noisyRun p Φ ρ₀ j
  let M := targetRead (pairs (Fin k → Bool))
  have hF : F = M.measure (Γ x) true := by
    simp only [F, M, Γ, D, x]; rw [rest_is_decoder]
  refine ⟨M.measure (Γ (pinching_map π x)) true, ?_, (M.measure _ true).2.2, ?_, ?_⟩
  · obtain ⟨w, τ, decomp⟩ := decoded_ensemble x D
    have h := separable_score _ w τ (fun a => D (basisState a)) decomp
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  · intro pos
    rw [hF] at pos
    exact positive_comparison x π Γ M true pos
  · have h := decoded_binary x π Γ M
    rw [hF]
    have e : coherence x = Sᵥₙ (pinching_map π x) - Sᵥₙ x := by
      simp only [coherence, TickBudget.coherence, erased_all]
      rfl
    rw [e]
    exact h

/-- Of the extra uncertainty a complete wash would create, a tick creates at
    least the fraction `b = 1 - (1-2p)²`. -/
theorem tick_gain (dial : SingleSiteDial k n p) (x : MState ((Fin k → Bool) × (Fin n → Bool))) :
    (1 - (1 - 2*(p:ℝ))^2) * coherence x ≤
      Sᵥₙ (((CPTPMap.id (dIn := Fin k → Bool)).prod (boxNoise p (List.finRange n))) x) - Sᵥₙ x := by
  have fix : ∀ (i : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p i x) = erase i x := fun i x => pinch_after_phase p _ x
  have comm : ∀ (i j : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p j x) = noise p j (erase i x) := fun i j x => pinch_phase_comm p _ _ x
  have other : ∀ (i j : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      TickBudget.defect erase Sᵥₙ i (noise p j x) ≤ TickBudget.defect erase Sᵥₙ i x :=
    fun i j x => other_site p _ _ x
  rw [joint_noise]
  exact TickBudget.layer_gain fix comm other (sq_nonneg _) dial _ x

/-- The count over `T` ticks, in nats, for any readout floor `ell` met at every tick. -/
private theorem budget (dial : SingleSiteDial k n p) (unital : ∀ j, (Φ j).map 1 = 1)
    (T : ℕ) (ell : ℝ) (read : ∀ j < T, ell ≤ coherence (noisyRun p Φ ρ₀ j)) :
    (1 - (1 - 2*(p:ℝ))^2) * T * ell ≤ (1 - 2*(p:ℝ))^2 * ((n + k) * Real.log 2) := by
  have ha1 : (1 - 2*(p:ℝ))^2 ≤ 1 := by nlinarith [p.2.1, p.2.2]
  have fix : ∀ (i : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p i x) = erase i x := fun i x => pinch_after_phase p _ x
  have comm : ∀ (i j : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p j x) = noise p j (erase i x) := fun i j x => pinch_phase_comm p _ _ x
  have cap : Sᵥₙ (run p Φ ρ₀ T) ≤ (n + k) * Real.log 2 := by
    have h := Sᵥₙ_le_log_d (run p Φ ρ₀ T)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    linarith
  have t := TickBudget.ticks_bound (fun j => Sᵥₙ (run p Φ ρ₀ j)) (fun j => coherence (run p Φ ρ₀ j))
    (fun j => coherence (noisyRun p Φ ρ₀ j)) T _ ell _ (sq_nonneg _) ha1
    (fun j _ => by
      have e := TickBudget.erased_noisy fix comm (List.finRange n) (run p Φ ρ₀ j)
      have c := local_control (Φ j) (unital j) (noisyRun p Φ ρ₀ j)
      rw [← run_succ] at c
      simp only [coherence, TickBudget.coherence, noisyRun, e] at c ⊢
      linarith)
    (fun j _ => TickBudget.tensorizes fix comm (fun i j x => other_site p _ _ x) (sq_nonneg _)
      dial _ _)
    read cap
  have s0 := Sᵥₙ_nonneg (run p Φ ρ₀ 0)
  nlinarith [sq_nonneg (1 - 2*(p:ℝ))]

/-- Row 91b in Lean, from the single-site dial estimate. A sealed box of `n`
    bits protects the partners of `k` safe bits under independent phase
    noise with chance `p` per bit per tick, with any unital control between
    ticks and any return channel at the end. Let `a = (1-2p)²`, `b = 1-a`,
    `F` the chance that the returned pairs pass the pair test, and `h(F)` the
    binary entropy in bits.
    (1) Each tick adds at least `b` times the coherence it finds.
    (2) `b T (k F - h(F)) ≤ a (n+k)`.
    (3) For one pair with `F > 1/2`, `b T (1 - h(F)) ≤ a (n+1)`, and for
        `0 < p < 1` the box lasts at most `a(n+1)/(b(1-h(F)))` ticks. -/
theorem sealed_memory (dial : SingleSiteDial k n p) (unital : ∀ j, (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) (T : ℕ) :
    let a := (1 - 2*(p:ℝ))^2
    let b := 1 - a
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ₀ T)) true
    let h := Real.binEntropy F / Real.log 2
    (∀ x : MState ((Fin k → Bool) × (Fin n → Bool)),
      b * coherence x ≤
        Sᵥₙ (((CPTPMap.id (dIn := Fin k → Bool)).prod (boxNoise p (List.finRange n))) x) - Sᵥₙ x) ∧
    b * T * (k * F - h) ≤ a * (n + k) ∧
    (k = 1 → 1/2 < F →
      b * T * (1 - h) ≤ a * (n + 1) ∧
      (0 < (p:ℝ) → (p:ℝ) < 1 → (T:ℝ) ≤ a * (n + 1) / (b * (1 - h)))) := by
  intro a b F h
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have F0 : 0 ≤ F := ((targetRead (pairs (Fin k → Bool))).measure _ true).2.1
  have F1 : F ≤ 1 := ((targetRead (pairs (Fin k → Bool))).measure _ true).2.2
  have b0 : 0 ≤ b := by simp only [b, a]; nlinarith [p.2.1, p.2.2]
  refine ⟨tick_gain dial, ?_, ?_⟩
  · by_cases hF : F = 0
    · have : k * F - h = 0 := by simp [h, hF]
      rw [this, mul_zero]; positivity
    have Fp : 0 < F := lt_of_le_of_ne F0 (Ne.symm hF)
    have bud := budget dial unital T (k * F * Real.log 2 - Real.binEntropy F) (fun j hj => by
      obtain ⟨v, vk, v1, vp, cost⟩ := tick_readout Λ T j hj
      exact (TickBudget.k_bit_cost k F0 F1 (vp Fp) v1 vk).trans cost)
    have e : k * F * Real.log 2 - Real.binEntropy F = Real.log 2 * (k * F - h) := by
      simp only [h]; field_simp
    rw [e] at bud
    have : Real.log 2 * (b * T * (k * F - h)) ≤ Real.log 2 * (a * (n + k)) := by
      simp only [a, b] at bud ⊢; nlinarith
    exact le_of_mul_le_mul_left this l2
  · rintro rfl hF
    have bud := budget dial unital T (Real.log 2 - Real.binEntropy F) (fun j hj => by
      obtain ⟨v, vk, _, vp, cost⟩ := tick_readout Λ T j hj
      exact (TickBudget.one_bit_cost hF.le F1 (vp (by linarith)) (by simpa using vk)).trans cost)
    have e : Real.log 2 - Real.binEntropy F = Real.log 2 * (1 - h) := by
      simp only [h]; field_simp
    rw [e] at bud
    have main : b * T * (1 - h) ≤ a * (n + 1) := by
      have : Real.log 2 * (b * T * (1 - h)) ≤ Real.log 2 * (a * (n + 1)) := by
        simp only [a, b] at bud ⊢; push_cast at bud ⊢; nlinarith
      exact le_of_mul_le_mul_left this l2
    refine ⟨main, fun p0 p1 => ?_⟩
    have hpos : 0 < 1 - h := by
      have := Real.binEntropy_lt_log_two.2 (show F ≠ 2⁻¹ by intro e; rw [e] at hF; norm_num at hF)
      simp only [h, sub_pos]
      rwa [div_lt_one l2]
    have bpos : 0 < b := by simp only [b, a]; nlinarith
    rw [le_div_iff₀ (mul_pos bpos hpos)]
    linarith [main]

/-- Blank or wipe supplies: if the run is reproduced by a sealed box with `m`
    extra bits, then for one pair with `F > 1/2` and `a > 0` it used at least
    `b T (1-h(F))/a - (n+1)` of them. -/
theorem supplies {m : ℕ} {Φ : ℕ → CPTPMap (Fin (n + m) → Bool) (Fin (n + m) → Bool)}
    {ρ₀ : MState ((Fin 1 → Bool) × (Fin (n + m) → Bool))}
    (dial : SingleSiteDial 1 (n + m) p) (unital : ∀ j, (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin (n + m) → Bool) (Fin 1 → Bool)) (T : ℕ) :
    let a := (1 - 2*(p:ℝ))^2
    let b := 1 - a
    let F : ℝ := (targetRead (pairs (Fin 1 → Bool))).measure
      (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ) (run p Φ ρ₀ T)) true
    let h := Real.binEntropy F / Real.log 2
    1/2 < F → 0 < a → b * T * (1 - h) / a - (n + 1) ≤ m := by
  intro a b F h hF ha
  have main := ((sealed_memory (ρ₀ := ρ₀) dial unital Λ T).2.2 rfl hF).1
  push_cast at main
  rw [div_sub' ha.ne', div_le_iff₀ ha]
  linarith

end SealedMemory

/-- info: 'SealedMemory.sealed_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SealedMemory.sealed_memory

/-- info: 'SealedMemory.supplies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SealedMemory.supplies
