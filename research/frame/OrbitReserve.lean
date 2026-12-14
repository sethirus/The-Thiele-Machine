import Site
import PairTest
import OrbitWeights

/- The selected times need not occur consecutively. Charge only them
   against the actual mass and entropy available in the sealed run. -/
noncomputable section
open QuantumMemory SealedMemory PairTest Finset Real
namespace OrbitReserve

variable {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
  (enc : CPTPMap Safe (Wire n))

def start := ((CPTPMap.id (dIn := Safe)).prod enc) (MState.pure (pairs Safe))

theorem nonneg (x : MState (Safe × Wire n)) : 0 ≤ coherence x := by
  unfold coherence TickBudget.coherence
  rw [erased_all]
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_zero, ← coherence_cost]
  exact EReal.coe_ennreal_nonneg _

def lost (j : ℕ) :=
  mass p Φ (start enc) j - (pt (noisyRun p Φ (start enc) j))⁻.trace

theorem gaps (j : ℕ) : 0 ≤ lost p Φ enc j ∧ lost p Φ enc j ≤
    mass p Φ (start enc) j - mass p Φ (start enc) (j+1) := by
  unfold lost
  constructor
  · apply sub_nonneg.mpr
    have h := local_loss (boxNoise p (List.finRange n)) (run p Φ (start enc) j)
    rw [joint_noise] at h
    exact h
  · apply sub_le_sub_left
    rw [mass,run_succ]
    exact local_loss _ _

variable {t : ℕ} (s : Finset ℕ) (sub : s ⊆ range t)
include sub in
theorem missing : (∑ j ∈ s, lost p Φ enc j) ≤ 1/2 := by
  have b := sum_le_sum_of_subset_of_nonneg (f := lost p Φ enc) sub
    (fun j _ _ => (gaps p Φ enc j).1)
  refine b.trans ((sum_le_sum fun j _ => (gaps p Φ enc j).2).trans ?_)
  rw [sum_range_sub']
  exact PairTest.budget p Φ enc t

set_option maxRecDepth 4096 in
include sub in
theorem room (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (unital : ∀ j, (Φ j).map 1 = 1) :
    (∑ j ∈ s, coherence (run p Φ (start enc) j)) ≤
      (n+1) * (log 2 / Fraction.gain p) := by
  let X := run p Φ (start enc)
  have gp : 0 < Fraction.gain p := by unfold Fraction.gain; nlinarith
  have e : Fraction.gain p = 1-(1-2*(p:ℝ))^2 := by unfold Fraction.gain; ring
  have gain (j : ℕ) : Fraction.gain p * coherence (X j) ≤
      Sᵥₙ (X (j+1)) - Sᵥₙ (X j) := by
    rw [e]
    have h := tick_gain (Site.all 1 n p) (X j)
    rw [joint_noise] at h
    have c := local_control (Φ j) (unital j) (noisyRun p Φ (start enc) j)
    rw [← run_succ (ρ₀ := start enc) (p := p) (Φ := Φ) j] at c
    exact h.trans (sub_le_sub c le_rfl)
  have cap : Sᵥₙ (X t) ≤ ((n:ℝ) + 1) * log 2 := by
    have q := Sᵥₙ_le_log_d (X t)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at q
    push_cast at q
    linarith
  have b := sum_le_sum_of_subset_of_nonneg (f := fun j => coherence (X j)) sub
    (fun j _ _ => nonneg _)
  refine b.trans ?_
  rw [← mul_div_assoc,le_div_iff₀' gp,mul_sum]
  have h := sum_le_sum (s := range t) fun j _ => gain j
  rw [sum_range_sub (fun j => Sᵥₙ (X j))] at h
  exact h.trans ((sub_le_self _ (Sᵥₙ_nonneg _)).trans cap)

include sub in
theorem selected {δ c : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (unital : ∀ j, (Φ j).map 1 = 1) (dp : 0 < δ) (cp : 0 < c)
    (hn : 1 < (n:ℝ)) (large : -4*log (2*Tuesdays.base p δ) ≤ log n)
    (many : c*t ≤ s.card)
    (day : ∀ j ∈ s, ∃ d : Tuesdays.Day n δ, d.C = coherence (run p Φ (start enc) j) ∧
      Tuesdays.loss p d = lost p Φ enc j) :
    (t:ℝ) ≤ (max 2 (8*Fraction.factor p δ)/c) * n/log n := by
  choose d hd using (fun j : s => day j.val j.property)
  apply Fraction.cap d hp half dp cp hn large
  · simpa using many
  · simp_rw [fun j => (hd j).2]
    rw [Finset.sum_coe_sort]
    exact missing p Φ enc s sub
  · simp_rw [fun j => (hd j).1]
    rw [Finset.sum_coe_sort (f := fun j => coherence (run p Φ (start enc) j))]
    exact room p Φ enc s sub hp half unital

/-- The remaining task concerns a single matrix and its sign translates.
    Family sizes and the grouping may differ at each selected tick. -/
def rows (x y : MState (Safe × Wire n)) : Prop :=
  ∃ (k : ℕ) (size : Fin k → ℕ) (a : ∀ i, Signed.Weights n (size i)),
    (∑ i, Signed.total (Signed.minus (a i).z)) = (pt x)⁻.trace ∧
    (∑ i, Signed.total (Signed.minus (Piles.after (a i).r p (a i).z))) = (pt y)⁻.trace ∧
    (∑ i, Signed.total (a i).w) = 1 ∧
    (∑ i, Signed.charge (a i)) ≤ coherence x

include sub in
theorem from_readings {δ c : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (unital : ∀ j, (Φ j).map 1 = 1) (dp : 0 < δ) (cp : 0 < c)
    (hn : 1 < (n:ℝ)) (large : -4*log (2*Tuesdays.base p δ) ≤ log n)
    (many : c*t ≤ s.card) (Λ : CPTPMap (Wire n) Safe)
    (ok : 1/2 + δ ≤ readout p Φ (start enc) Λ t)
    (groups : ∀ j ∈ s, rows p (run p Φ (start enc) j) (noisyRun p Φ (start enc) j)) :
    (t:ℝ) ≤ (max 2 (8*Fraction.factor p δ)/c) * n/log n := by
  apply selected p Φ enc s sub hp half unital dp cp hn large many
  intro j hj
  obtain ⟨k,size,a,before,after,full,charge⟩ := groups j hj
  have b := stays p Φ (start enc) Λ (mem_range.mp (sub hj)).le ok
  obtain ⟨d,hd,h⟩ := PositiveDay.build a (nonneg _) (b.trans_eq before.symm) full charge
  refine ⟨d,hd,?_⟩
  rw [h,before,after]
  rfl
#print axioms nonneg
#print axioms gaps
#print axioms room
#print axioms missing
#print axioms selected
#print axioms from_readings
end OrbitReserve
