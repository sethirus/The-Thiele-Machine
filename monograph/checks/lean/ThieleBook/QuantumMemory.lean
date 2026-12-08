import ThieleBook.MemoryReadings
import ThieleBook.MemoryPinching
import QuantumInfo.Finite.Entropy.DPI

noncomputable section
open scoped RealInnerProductSpace BigOperators Matrix

namespace QuantumMemory
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] [DecidableEq B]

/-- Data processing by a local decoder, including a finite untouched reference. -/
theorem local_decoder (Λ : CPTPMap A B) (ρ σ : MState (R × A)) :
  qRelativeEnt (((CPTPMap.id (dIn := R)).prod Λ) ρ) (((CPTPMap.id (dIn := R)).prod Λ) σ) ≤ qRelativeEnt ρ σ :=
  sandwichedRenyiEntropy_DPI_eq_one ρ σ ((CPTPMap.id (dIn := R)).prod Λ)

/-- Data processing by the actual completely positive measurement channel.
    Only the classical distribution of the two outcomes is retained. -/
theorem two_outcomes (M : POVM Bool A) (ρ σ : MState A) :
  qRelativeEnt (MState.ofClassical (M.measure ρ)) (MState.ofClassical (M.measure σ)) ≤
    qRelativeEnt ρ σ := by
  simpa only [← POVM.measureDiscard_apply] using
    (sandwichedRenyiEntropy_DPI_eq_one ρ σ M.measureDiscard)


open scoped BigOperators
private theorem unsupported {ρ σ : MState A} (hk : ¬ σ.M.ker ≤ ρ.M.ker) :
    qRelativeEnt ρ σ = ⊤ := by
  unfold qRelativeEnt SandwichedRelRentropy
  rw [dif_pos (zero_lt_one : (0:ℝ)<1), dif_neg hk]

private theorem diagonal_cost {d : Type*} [Fintype d] [DecidableEq d]
    (p q : ProbDistribution d) :
  ((∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (q i)) : ℝ) : EReal) ≤
    (qRelativeEnt (MState.ofClassical p) (MState.ofClassical q)).toEReal := by
  by_cases h : (MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker
  · rw [qRelativeEnt_ker h]
    apply le_of_eq
    congr 1
    exact (MatrixReadings.diag_inner p q).symm
  · rw [unsupported h]
    exact le_top

/-- Measurement data processing with the explicit finite two-outcome cost.
    When the comparison has insufficient support the quantum cost is infinite. -/
theorem measured_binary_cost (M : POVM Bool A) (ρ σ : MState A) :
   ((∑ i, (M.measure ρ i : ℝ) * (Real.log (M.measure ρ i) - Real.log (M.measure σ i)) : ℝ) : EReal)
     ≤ (qRelativeEnt ρ σ).toEReal := by
  exact (diagonal_cost _ _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (two_outcomes M ρ σ))

/-- A different-site channel commutes with the measured pinching. -/
theorem coherence_after_channel (Φ : CPTPMap A B) (σ : MState A) (τ : MState B)
    (ρ : MState A) (comm : Φ (pinching_map σ ρ) = pinching_map τ (Φ ρ)) :
    Sᵥₙ (pinching_map τ (Φ ρ)) - Sᵥₙ (Φ ρ) ≤ Sᵥₙ (pinching_map σ ρ) - Sᵥₙ ρ := by
  have h := sandwichedRenyiEntropy_DPI_eq_one ρ (pinching_map σ ρ) Φ
  change qRelativeEnt (Φ ρ) (Φ (pinching_map σ ρ)) ≤ qRelativeEnt ρ (pinching_map σ ρ) at h
  rw [comm] at h
  have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [coherence_cost, coherence_cost] at e
  exact EReal.coe_le_coe_iff.mp e

theorem other_site (p : Prob) (b : A → Bool) (r : ProbDistribution A) (ρ : MState A) :
   Sᵥₙ (pinching_map (MState.ofClassical r) (phase p b ρ)) - Sᵥₙ (phase p b ρ) ≤
   Sᵥₙ (pinching_map (MState.ofClassical r) ρ) - Sᵥₙ ρ :=
  coherence_after_channel _ _ _ _ (commute_phase r p b ρ)

private theorem cost_uniform [Nonempty A] (ρ : MState A) :
    (qRelativeEnt ρ MState.uniform).toEReal =
      ((- Sᵥₙ ρ - Real.log (1 / Fintype.card A) : ℝ) : EReal) := by
  let σ : MState A := MState.uniform
  letI : σ.M.NonSingular := HermitianMat.nonSingular_of_posDef MState.uniform_posDef
  have hk : σ.M.ker ≤ ρ.M.ker := by simp [HermitianMat.nonSingular_ker_bot]
  have hlog : σ.M.log = Real.log (1 / Fintype.card A) • 1 :=
    MatrixReadings.uniform_log σ.M rfl
  change (qRelativeEnt ρ σ).toEReal = _
  rw [qRelativeEnt_ker hk, inner_sub_right, hlog, real_inner_smul_right, HermitianMat.inner_one,
    ρ.tr, mul_one, Sᵥₙ_eq_neg_trace_log, neg_neg, real_inner_comm ρ.M]

theorem unital_uniform [Nonempty A] (Φ : CPTPMap A A) (unital : Φ.map 1 = 1) :
    Φ MState.uniform = MState.uniform := by
  have mat : (MState.uniform : MState A).m =
       (1 / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ) := by
    ext i j : 1
    change (Matrix.diagonal (fun _ : A => ((1 / (Fintype.card A : ℝ) : ℝ) : ℂ))) i j = _
    by_cases h : i=j <;> simp [h]
  apply MState.ext
  apply HermitianMat.ext
  change (Φ MState.uniform).m = MState.uniform.m
  rw [CPTPMap.mat_coe_eq_apply_mat, mat, map_smul, unital]

open scoped Kronecker in
theorem local_unital (Φ : CPTPMap A A) (h : Φ.map 1 = 1) :
    (((CPTPMap.id (dIn := R)).prod Φ).map (1 : Matrix (R × A) (R × A) ℂ)) = 1 := by
  change MatrixMap.kron _ _ (1 : Matrix (R × A) (R × A) ℂ) = 1
  rw [← Matrix.one_kronecker_one, MatrixMap.kron_map_of_kron_state, h]
  rfl

/-- A channel fixing the uniform state cannot consume the closed machine's
    entropy budget. This includes each unital inter-tick control. -/
theorem control_entropy [Nonempty A] (Φ : CPTPMap A A) (fix : Φ MState.uniform = MState.uniform)
    (ρ : MState A) : Sᵥₙ ρ ≤ Sᵥₙ (Φ ρ) := by
  have h := sandwichedRenyiEntropy_DPI_eq_one ρ MState.uniform Φ
  change qRelativeEnt (Φ ρ) (Φ MState.uniform) ≤ qRelativeEnt ρ MState.uniform at h
  rw [fix] at h
  have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  rw [cost_uniform, cost_uniform] at e
  linarith [EReal.coe_le_coe_iff.mp e]

/-- A unital control acting on the computer alone preserves the joint
    entropy floor even when the computer is correlated with the reference. -/
theorem local_control [Nonempty R] [Nonempty A] (Φ : CPTPMap A A)
    (unital : Φ.map 1 = 1) (ρ : MState (R × A)) :
    Sᵥₙ ρ ≤ Sᵥₙ (((CPTPMap.id (dIn := R)).prod Φ) ρ) :=
  control_entropy _ (unital_uniform _ (local_unital Φ unital)) ρ

/-- Data processing from the post-noise state, through the rest of the
    decoder and a binary effect, bounds precisely the measured cost in nats. -/
theorem decoded_readout (ρ σ : MState A) (Λ : CPTPMap A B) (M : POVM Bool B) :
    ∑ i, (M.measure (Λ ρ) i : ℝ) * (Real.log (M.measure (Λ ρ) i) -
        Real.log (M.measure (Λ (pinching_map σ ρ)) i)) ≤
          Sᵥₙ (pinching_map σ ρ) - Sᵥₙ ρ := by
  have m := measured_binary_cost M (Λ ρ) (Λ (pinching_map σ ρ))
  have h := sandwichedRenyiEntropy_DPI_eq_one ρ (pinching_map σ ρ) Λ
  have g := m.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  exact EReal.coe_le_coe_iff.mp (g.trans_eq (coherence_cost ρ σ))

private theorem fail_probability (p : ProbDistribution Bool) :
    (p false : ℝ) = 1-(p true : ℝ) := by
  have h := p.2
  change (∑ i : Bool, (p i : ℝ)) = 1 at h
  simp only [Fintype.sum_bool] at h
  linarith

/-- Expanding two outcomes gives the exact logarithms used by the Coq
    readout bound. Zero terms use the convention x log x = 0 at x = 0. -/
theorem decoded_binary (ρ σ : MState A) (Λ : CPTPMap A B) (M : POVM Bool B) :
    let F : ℝ := M.measure (Λ ρ) true
    let a : ℝ := M.measure (Λ (pinching_map σ ρ)) true
    F * (Real.log F - Real.log a) +
      (1-F) * (Real.log (1-F) - Real.log (1-a)) ≤ Sᵥₙ (pinching_map σ ρ) - Sᵥₙ ρ := by
  dsimp only
  have h := decoded_readout ρ σ Λ M
  simpa only [Fintype.sum_bool, fail_probability, add_comm] using h

/-- Finite relative entropy excludes a positive-probability outcome with
    zero comparison probability. The coordinate vector tests the kernel. -/
theorem measured_support (M : POVM Bool A) (ρ σ : MState A)
    (fin : qRelativeEnt ρ σ ≠ ⊤) (i : Bool) (z : (M.measure σ i : ℝ) = 0) :
    (M.measure ρ i : ℝ) = 0 := by
  let p := M.measure ρ
  let q := M.measure σ
  have ker : (MState.ofClassical q).M.ker ≤ (MState.ofClassical p).M.ker := by
    by_contra hk
    have inf : qRelativeEnt (MState.ofClassical p) (MState.ofClassical q) = ⊤ := by
      exact unsupported hk
    have h := two_outcomes M ρ σ
    change qRelativeEnt (MState.ofClassical p) (MState.ofClassical q) ≤ _ at h
    rw [inf] at h
    exact fin (top_unique h)
  exact supported_event p q i ker z

theorem positive_comparison (ρ σ : MState A) (Λ : CPTPMap A B) (M : POVM Bool B)
    (i : Bool) (success : 0 < (M.measure (Λ ρ) i : ℝ)) :
    0 < (M.measure (Λ (pinching_map σ ρ)) i : ℝ) := by
  have fin : qRelativeEnt ρ (pinching_map σ ρ) ≠ ⊤ := by
    intro inf
    have h := coherence_cost ρ σ
    rw [inf] at h
    exact EReal.coe_ne_top _ h.symm
  have output := ne_top_of_le_ne_top fin (sandwichedRenyiEntropy_DPI_eq_one ρ (pinching_map σ ρ) Λ)
  have positive := (M.measure (Λ (pinching_map σ ρ)) i).2.1
  apply lt_of_le_of_ne positive
  intro eq
  exact (ne_of_gt success) (measured_support M (Λ ρ) (Λ (pinching_map σ ρ)) output i eq.symm)

open scoped Kronecker in
/-- The very same separable state witnesses the relative entropy and the
    binary readout bounds for the actual output of a local decoder. -/
theorem comparison_after_decoder [Nonempty R] [Nonempty A] (ρ : MState (R × A))
    (Λ : CPTPMap A B) (M : POVM Bool (R × B)) :
    let Γ := (CPTPMap.id (dIn := R)).prod Λ
    let π := MState.ofClassical (fullLabel (R := R) (A := A))
    let gap := Sᵥₙ (pinching_map π ρ) - Sᵥₙ ρ
    let F : ℝ := M.measure (Γ ρ) true
    ∃ σ : MState (R × B),
      (∃ (w : ProbDistribution A) (τ : A → MState R),
        σ.m = ∑ j : A, (w j : ℝ) • ((τ j).m ⊗ₖ (Λ (basisState j)).m)) ∧
      (qRelativeEnt (Γ ρ) σ).toEReal ≤ (gap : EReal) ∧
      (let a : ℝ := M.measure σ true
       F * (Real.log F - Real.log a) + (1-F) * (Real.log (1-F) - Real.log (1-a)) ≤ gap) := by
  let π := MState.ofClassical (fullLabel (R := R) (A := A))
  let Γ := (CPTPMap.id (dIn := R)).prod Λ
  refine ⟨Γ (pinching_map π ρ), decoded_ensemble ρ Λ, ?_, decoded_binary ρ π Γ M⟩
  have h := local_decoder Λ ρ (pinching_map π ρ)
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h).trans_eq (coherence_cost ρ π)

open scoped Kronecker in
/-- The finite separable states, including ensembles with zero weights. -/
def hasProductEnsemble (σ : MState (R × B)) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → MState R) (v : Fin n → MState B),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    σ.m = ∑ j, w j • ((u j).m ⊗ₖ (v j).m)

open scoped Kronecker in
private theorem product_ensemble_of_finite {ι : Type*} [Fintype ι] (σ : MState (R × B))
    (w : ProbDistribution ι) (u : ι → MState R) (v : ι → MState B)
    (decomp : σ.m = ∑ j, (w j : ℝ) • ((u j).m ⊗ₖ (v j).m)) : hasProductEnsemble σ := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => (w (e j) : ℝ), u ∘ e, v ∘ e,
    fun j => (w (e j)).2.1, ?_, ?_⟩
  · exact (e.sum_comp (fun j => (w j : ℝ))).trans w.2
  · exact decomp.trans (e.sum_comp (fun j => (w j : ℝ) • ((u j).m ⊗ₖ (v j).m))).symm

/-- Relative entropy of entanglement in natural units. -/
def entanglement (ω : MState (R × B)) : ENNReal :=
  sInf (Set.range fun σ : {σ : MState (R × B) // hasProductEnsemble σ} => qRelativeEnt ω σ.val)

/-- The post-noise coherence bounds the infimum over all separable comparison
states, with exactly the same untouched reference as the run. -/
theorem entanglement_after_decoder [Nonempty R] [Nonempty A] (ρ : MState (R × A))
    (Λ : CPTPMap A B) :
    let Γ := (CPTPMap.id (dIn := R)).prod Λ
    let π := MState.ofClassical (fullLabel (R := R) (A := A))
    (entanglement (Γ ρ)).toEReal ≤ ((Sᵥₙ (pinching_map π ρ) - Sᵥₙ ρ : ℝ) : EReal) := by
  let Γ := (CPTPMap.id (dIn := R)).prod Λ
  let π := MState.ofClassical (fullLabel (R := R) (A := A))
  let σ := Γ (pinching_map π ρ)
  obtain ⟨w,u,decomp⟩ := decoded_ensemble ρ Λ
  have sep : hasProductEnsemble σ :=
    product_ensemble_of_finite σ w u (fun j => Λ (basisState j)) decomp
  have least : entanglement (Γ ρ) ≤ qRelativeEnt (Γ ρ) σ := sInf_le ⟨⟨σ,sep⟩,rfl⟩
  have h := least.trans (local_decoder Λ ρ (pinching_map π ρ))
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h).trans_eq (coherence_cost ρ π)

end QuantumMemory

/-- info: 'QuantumMemory.local_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.local_decoder

/-- info: 'QuantumMemory.two_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.two_outcomes

/-- info: 'QuantumMemory.measured_binary_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.measured_binary_cost

/-- info: 'QuantumMemory.other_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.other_site

/-- info: 'QuantumMemory.control_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.control_entropy

/-- info: 'QuantumMemory.decoded_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.decoded_binary

/-- info: 'QuantumMemory.positive_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.positive_comparison

/-- info: 'QuantumMemory.comparison_after_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.comparison_after_decoder

/-- info: 'QuantumMemory.local_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.local_control

/-- info: 'QuantumMemory.entanglement_after_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.entanglement_after_decoder
