import Labels
import Events
import TwoBudgets

/- Conditional join for 91d. The hypotheses are local matrix estimates.
   No bound on cumulative loss, number of ticks or success is built into them. -/
noncomputable section
open scoped Matrix ComplexOrder
open QuantumMemory SealedMemory PairTest Spill Real
namespace Joined
variable {n : ℕ}

abbrev Label := Bool × Safe
/-- The remaining estimates concern just the cut and its entropy.
    The sign measurement is constructed below. -/
def charged (n : ℕ) (δ : ℝ) :=
  ∀ x : MState (Safe × Wire n), δ ≤ (pt x)⁻.trace → (pt x)⁻.trace ≤ 1/2 →
    ∃ U V : H (Safe × Wire n),
      0 ≤ U ∧ 0 ≤ V ∧ U ≤ (pt x)⁺ ∧ V ≤ (pt x)⁻ ∧
      ((pt x)⁺-U).trace + ((pt x)⁻-V).trace ≤ δ/2 ∧
      ∀ J : MState (Label × Wire n),
        (U.trace + V.trace) • J.M = Labels.block U V →
        (U.trace + V.trace) * (Sᵥₙ (TickBudget.erased erase (List.finRange n) J) - Sᵥₙ J)
          ≤ 4 * (4/δ) * (coherence x + log 2)

def B (δ K : ℝ) := 8*(4/δ)*K/δ
def A (δ K : ℝ) := δ/2 * exp (-(B δ K+4/δ)*log 2)

variable {p : Prob} {δ K : ℝ}
  (Φ : ℕ → CPTPMap (Wire n) (Wire n))
  (enc : CPTPMap Safe (Wire n)) (Λ : CPTPMap (Wire n) Safe)

def start (enc : CPTPMap Safe (Wire n)) :=
  ((CPTPMap.id (dIn := Safe)).prod enc) (MState.pure (pairs Safe))

theorem at_most (j : ℕ) : mass p Φ (start enc) j ≤ 1/2 := by
  have h := local_loss (later p Φ 0 j) (run p Φ (start enc) 0)
  rw [← run_add, Nat.zero_add] at h
  have s : mass p Φ (start enc) 0 ≤ (bell Safe)⁻.trace :=
    local_loss enc (MState.pure (pairs Safe))
  rw [starting safe_two] at s
  exact le_trans h s

set_option maxRecDepth 4096 in
theorem payment (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K)
    {j t : ℕ} (before : j < t)
    (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    A δ K * exp (-B δ K * coherence (run p Φ (start enc) j)) ≤
      mass p Φ (start enc) j - mass p Φ (start enc) (j+1) := by
  let x := run p Φ (start enc) j
  have upper : (pt x)⁻.trace ≤ 1/2 := at_most Φ enc j
  have lower : δ ≤ (pt x)⁻.trace := stays p Φ (start enc) Λ before.le endtest
  obtain ⟨U,V,u0,v0,u,v,lost,price⟩ := cut x lower upper
  let w := U.trace + V.trace
  have maxw : w ≤ 2 := by
    have z := (HermitianMat.inner_ge_zero (sub_nonneg.mpr u)
      (show 0 ≤ (1 : H (Safe × Wire n)) by exact zero_le_one))
    have z' := (HermitianMat.inner_ge_zero (sub_nonneg.mpr v)
      (show 0 ≤ (1 : H (Safe × Wire n)) by exact zero_le_one))
    rw [HermitianMat.inner_one, HermitianMat.trace_sub] at z z'
    have e := congrArg (fun y : H (Safe × Wire n) => y.trace)
      (HermitianMat.posPart_add_negPart (pt x))
    dsimp only at e
    rw [HermitianMat.trace_sub, pt_one] at e
    unfold w
    linarith
  let P := test (pt (noisyRun p Φ (start enc) j))
  have hp : 0 ≤ P ∧ 0 ≤ 1-P := effects _
  obtain ⟨hr,hv⟩ := two_readings p Φ (start enc) Λ before endtest U V u v lost
  have rw' : wrong (layer n fair) P U V ≤ w :=
    (bounded (layer n fair) hp.1 hp.2 u0 v0).2
  have vw : wrong (layer n p) P U V ≤ w :=
    (bounded (layer n p) hp.1 hp.2 u0 v0).2
  have rp : 0 < wrong (layer n fair) P U V := lt_of_lt_of_le (by positivity) hr
  have wp := rp.trans_le rw'
  obtain ⟨J,lab⟩ := Labels.state u0 v0 wp
  have cost := price J lab
  let M := Labels.observe hp.1 hp.2
  have read (q : Prob) : wrong (layer n q) P U V =
      w * (M.measure (((CPTPMap.id (dIn := Label)).prod (boxNoise q (List.finRange n))) J)
        true : ℝ) := Labels.same hp.1 hp.2 lab (boxNoise q (List.finRange n))
  have ef := read fair
  rw [joint_noise, fair_erase] at ef
  rw [ef] at rp
  obtain ⟨vp,b⟩ := Events.scaled M _ _ wp (Events.phases step J) rp
  rw [← read p] at vp
  rw [← ef, ← read p] at b
  refine le_trans ?_ hv
  apply TwoBudgets.spill (a := 4/δ) (k := K) (C := coherence x) dp hr rw' maxw vp vw
  refine b.trans ?_
  calc
    _ = K * (w * (Sᵥₙ (TickBudget.erased erase (List.finRange n) J) - Sᵥₙ J)) := by ring
    _ ≤ K * (4 * (4/δ) * (coherence x + log 2)) := mul_le_mul_of_nonneg_left cost kp
    _ = 4 * (4/δ) * K * (coherence x + log 2) := by ring

def slope (p : Prob) (δ K : ℝ) := B δ K / (1-(1-2*(p:ℝ))^2) * log 2

set_option maxRecDepth 4096 in
/-- Conditional finite lifetime bound. The rate is independent of the
    encoding, the sequence of unital controllers and the final decoder. -/
theorem ceiling (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K)
    (noisePos : 0 < 1-(1-2*(p:ℝ))^2)
    (dial : SingleSiteDial 1 n p) (unital : ∀ j, (Φ j).map 1 = 1)
    {t : ℕ} (tp : 0 < t)
    (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    (t:ℝ)*log (2*A δ K*t) ≤ slope p δ K * (n+1) := by
  let X := run p Φ (start enc)
  let l := 1-(1-2*(p:ℝ))^2
  have lp : 0 < l := noisePos
  have rate : 0 ≤ B δ K/l := by unfold B; positivity
  have gain (j : ℕ) : l * coherence (X j) ≤ Sᵥₙ (X (j+1)) - Sᵥₙ (X j) := by
    have h := tick_gain dial (X j)
    rw [joint_noise] at h
    have c := local_control (Φ j) (unital j) (noisyRun p Φ (start enc) j)
    rw [← run_succ (ρ₀ := start enc) (p := p) (Φ := Φ) j] at c
    exact h.trans (sub_le_sub c le_rfl)
  have full := budget (p := p) Φ enc t
  have h := TwoBudgets.logarithmic t tp (mass p Φ (start enc))
    (fun j => -Sᵥₙ (X j)) (A δ K) (B δ K/l) (by unfold A; positivity) full
    (fun j hj => by
      refine le_trans ?_ (payment Φ enc Λ step cut dp kp hj endtest)
      apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
      apply exp_le_exp.mpr
      have r := mul_le_mul_of_nonneg_left (gain j) rate
      rw [← mul_assoc, div_mul_cancel₀ _ lp.ne'] at r
      change - (B δ K / l) * (-Sᵥₙ (X j) - -Sᵥₙ (X (j+1))) ≤ - B δ K * coherence (X j)
      linarith)
  have cap : Sᵥₙ (X t) ≤ ((n:ℝ) + 1) * log 2 := by
    have q := Sᵥₙ_le_log_d (X t)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at q
    push_cast at q
    linarith
  have e : -Sᵥₙ (X 0) - -Sᵥₙ (X t) ≤ ((n:ℝ) + 1)*log 2 := by
    linarith [Sᵥₙ_nonneg (X 0)]
  exact h.trans ((mul_le_mul_of_nonneg_left e rate).trans_eq (by unfold slope l; ring))


theorem upper (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K)
    (noisePos : 0 < 1-(1-2*(p:ℝ))^2)
    (dial : SingleSiteDial 1 n p) (unital : ∀ j, (Φ j).map 1 = 1)
    (hn : 1 < (n:ℝ)) (large : -4*log (2*A δ K) ≤ log n)
    {t : ℕ} (tp : 0 < t)
    (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    (t:ℝ) ≤ max 2 (8*slope p δ K) * n / log n := by
  have b : 0 ≤ slope p δ K := by
    unfold slope B
    have := log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  exact TwoBudgets.upper (Nat.cast_nonneg _) hn (by unfold A; positivity) b large
    (ceiling Φ enc Λ step cut dp kp noisePos dial unital tp endtest)
#print axioms at_most
#print axioms payment
#print axioms ceiling
#print axioms upper
end Joined
