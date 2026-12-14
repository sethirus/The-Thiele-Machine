import ThieleBook.SealedMemory

/- Binary readout of the proposed reverse comparison. This step applies
   to any finite pair of states, without a basis assumption. -/
noncomputable section
open QuantumMemory Real

namespace Events
variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem other (p : ProbDistribution Bool) :
    (p false : ℝ) = 1-(p true : ℝ) := by
  have h := p.2
  change (∑ i : Bool, (p i : ℝ)) = 1 at h
  simp only [Fintype.sum_bool] at h
  linarith

theorem event (M : POVM Bool A) (ρ σ : MState A) {cost : ℝ}
    (finite : (qRelativeEnt ρ σ).toEReal ≤ (cost : EReal))
    (yes : 0 < (M.measure ρ true : ℝ)) :
    let r : ℝ := M.measure ρ true
    let q : ℝ := M.measure σ true
    0 < q ∧ -r * log q - log 2 ≤ cost := by
  intro r q
  have fin : qRelativeEnt ρ σ ≠ ⊤ := by
    intro e
    rw [e] at finite
    exact EReal.coe_ne_top _ (top_unique finite)
  have hq : 0 ≤ q := (M.measure σ true).2.1
  have hq1 : q ≤ 1 := (M.measure σ true).2.2
  have hr : r ≤ 1 := (M.measure ρ true).2.2
  constructor
  · exact lt_of_le_of_ne hq fun e => yes.ne' (measured_support M ρ σ fin true e.symm)
  have h := EReal.coe_le_coe_iff.mp ((measured_binary_cost M ρ σ).trans finite)
  rw [Fintype.sum_bool, other, other] at h
  change r*(log r - log q) + (1-r)*(log (1-r) - log (1-q)) ≤ cost at h
  have ent : binEntropy r ≤ log 2 := binEntropy_le_log_two
  rw [binEntropy, log_inv, log_inv] at ent
  have miss := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
    (log_nonpos (sub_nonneg.mpr hq1) (sub_le_self (1:ℝ) hq))
  linarith

theorem half (M : POVM Bool A) (ρ σ : MState A) {cost : ℝ}
    (finite : (qRelativeEnt ρ σ).toEReal ≤ (cost : EReal))
    (yes : 1/2 ≤ (M.measure ρ true : ℝ)) :
    exp (-2*cost)/4 ≤ (M.measure σ true : ℝ) := by
  obtain ⟨pos,b⟩ := event M ρ σ finite (by linarith)
  have l := mul_le_mul_of_nonpos_right yes (log_nonpos pos.le (M.measure σ true).2.2)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_mul pos.ne' (by norm_num),
      show (4:ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  linarith

open SealedMemory
variable [Nonempty A]

/-- Single unproved analytic step. The second input can be different
    from the first after the very first bit has been processed. -/
def One (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (p : Prob) (K : ℝ) :=
  ∀ (b : A → Bool) (ρ σ : MState A) (c : ℝ),
    (qRelativeEnt ρ σ).toEReal ≤ (c : EReal) →
    (qRelativeEnt (bitPinch b ρ) (phase p b σ)).toEReal ≤
      ((c + K*(Sᵥₙ (bitPinch b ρ)-Sᵥₙ ρ) : ℝ) : EReal)

/-- An arbitrary list of phase mirrors. The per-step price telescopes
    along the fully washed path even for a singular initial state. -/
theorem telescope {p : Prob} {K : ℝ} (step : One A p K) (x : MState A)
    {ι : Type*} (b : ι → A → Bool) (l : List ι) :
    let y := TickBudget.erased (fun i => bitPinch (b i)) l x
    let z := TickBudget.noisy (fun i => phase p (b i)) l x
    (qRelativeEnt y z).toEReal ≤ ((K*(Sᵥₙ y-Sᵥₙ x) : ℝ) : EReal) := by
  induction l with
  | nil =>
    dsimp only [TickBudget.erased, TickBudget.noisy]
    rw [qRelativeEnt_ker (le_refl x.M.ker)]
    simp
  | cons i is ih =>
    dsimp only at ih ⊢
    rw [TickBudget.erased, TickBudget.noisy]
    exact (step (b i) _ _ _ ih).trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- The instantiated comparison on the joint memory and an arbitrary
    reference. Both outputs come from the same initial state. -/
theorem phases {n : ℕ} {p : Prob} {K : ℝ}
    (step : One (A × (Fin n → Bool)) p K) (x : MState (A × (Fin n → Bool))) :
    let y := TickBudget.erased erase (List.finRange n) x
    let z := ((CPTPMap.id (dIn := A)).prod (boxNoise p (List.finRange n))) x
    (qRelativeEnt y z).toEReal ≤ ((K*(Sᵥₙ y-Sᵥₙ x) : ℝ) : EReal) := by
  dsimp only
  rw [joint_noise]
  exact telescope step x (fun i z => z.2 i) (List.finRange n)

/- Undo normalization of a positive event before charging its cost. -/
omit [Nonempty A] in
theorem scaled (M : POVM Bool A) (ρ σ : MState A) {w c : ℝ} (wp : 0 < w)
    (finite : (qRelativeEnt ρ σ).toEReal ≤ (c : EReal))
    (yes : 0 < w*(M.measure ρ true : ℝ)) :
    let r := w*(M.measure ρ true : ℝ)
    let v := w*(M.measure σ true : ℝ)
    0 < v ∧ r * log (w/v) - w * log 2 ≤ w*c := by
  intro r v
  have rp : 0 < (M.measure ρ true : ℝ) := pos_of_mul_pos_right yes wp.le
  obtain ⟨vp, b⟩ := event M ρ σ finite rp
  have q : 0 < v := mul_pos wp vp
  refine ⟨q, ?_⟩
  rw [log_div wp.ne' q.ne', show v = w*(M.measure σ true : ℝ) by rfl,
      log_mul wp.ne' vp.ne']
  unfold r
  linarith [mul_le_mul_of_nonneg_left b wp.le]

#print axioms event
#print axioms half
#print axioms telescope
#print axioms phases
#print axioms scaled
end Events
