import Charge
import Uniform

/- A control may cool the box. Count entropy changes across noise and
   across control separately. No assumption of unitality in either bill. -/
noncomputable section
open Real Finset QuantumMemory SealedMemory PairTest Joined
namespace Refill
variable {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (enc : CPTPMap Safe (Wire n))

def before (j : ℕ) := Sᵥₙ (run p Φ (start enc) j)
def afterNoise (j : ℕ) := Sᵥₙ (noisyRun p Φ (start enc) j)
def gain (t : ℕ) := ∑ j ∈ range t, (afterNoise p Φ enc j - before p Φ enc j)
def removed (t : ℕ) := ∑ j ∈ range t, (afterNoise p Φ enc j - before p Φ enc (j+1))

theorem balance (t : ℕ) : gain p Φ enc t - removed p Φ enc t =
    before p Φ enc t - before p Φ enc 0 := by
  unfold gain removed
  rw [← sum_sub_distrib]
  simp_rw [sub_sub_sub_cancel_left]
  exact sum_range_sub (before p Φ enc) t

lemma capacity (x : MState (Safe × Wire n)) : Sᵥₙ x ≤ ((n:ℝ)+1)*log 2 := by
  have q := Sᵥₙ_le_log_d x
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at q
  push_cast at q
  linarith

theorem both (t : ℕ) : gain p Φ enc t ≤
    min (t * (((n:ℝ)+1)*log 2))
      (((n:ℝ)+1)*log 2 - before p Φ enc 0 + removed p Φ enc t) := by
  apply le_min
  · have h : gain p Φ enc t ≤ ∑ _j ∈ range t, (((n:ℝ)+1)*log 2) := by
      apply sum_le_sum
      intro j _
      exact (sub_le_self _ (Sᵥₙ_nonneg _)).trans (capacity _)
    simpa only [sum_const,card_range,nsmul_eq_mul] using h
  · have cap : before p Φ enc t ≤ ((n:ℝ)+1)*log 2 := capacity _
    linarith [balance p Φ enc t]

theorem paid (Λ : CPTPMap (Wire n) Safe) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    {t : ℕ} (tp : 0 < t) (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    (t:ℝ)*log (2*A δ (Uniform.K p)*t) ≤
      B δ (Uniform.K p) / (1-(1-2*(p:ℝ))^2) * gain p Φ enc t := by
  let K := Uniform.K p
  have kp : 0 < K := (Uniform.ranges hp half).2.2.2.2
  let l := 1-(1-2*(p:ℝ))^2
  have lp : 0 < l := by unfold l; nlinarith
  have rate : 0 ≤ B δ K/l := by unfold B; positivity
  have full := budget (p := p) Φ enc t
  have h := TwoBudgets.logarithmic t tp (mass p Φ (start enc))
    (fun j => -gain p Φ enc j) (A δ K) (B δ K/l) (by unfold A; positivity) full
  have step : Events.One (Label × Wire n) p K := Uniform.one hp half _
  have pay (j : ℕ) (hj : j < t) :
      A δ K * exp (-(B δ K/l)*(-gain p Φ enc j - -gain p Φ enc (j+1))) ≤
        mass p Φ (start enc) j - mass p Φ (start enc) (j+1) := by
    refine le_trans ?_ (payment Φ enc Λ step (Charge.paid dp) dp kp.le hj endtest)
    apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
    apply exp_le_exp.mpr
    have noise := tick_gain (Site.all 1 n p) (run p Φ (start enc) j)
    rw [joint_noise] at noise
    have rise : l * coherence (run p Φ (start enc) j) ≤
        afterNoise p Φ enc j - before p Φ enc j := noise
    have r := mul_le_mul_of_nonneg_left rise rate
    rw [← mul_assoc, div_mul_cancel₀ _ lp.ne'] at r
    rw [show gain p Φ enc (j+1) = gain p Φ enc j +
        (afterNoise p Φ enc j - before p Φ enc j) from sum_range_succ _ j]
    linarith
  have zero : gain p Φ enc 0 = 0 := by simp [gain]
  simpa only [zero, neg_zero, zero_sub, neg_neg] using h pay

#print axioms balance
#print axioms both
#print axioms paid
end Refill
