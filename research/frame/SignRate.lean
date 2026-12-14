import SignHistory

/- Select a positive reading exponent before seeing the machine.
   Move the fixed fee inside the logarithm, leaving a linear allowance
   in k and the same successor estimate as for the square account. -/
noncomputable section
open Real SignHistory SignRun ReadBlock ReadPair SuffixRate
namespace SignRate

def coefficient (q p : ℝ) := q^2/(1-p-q^2)/(1-q^2)
def extra (q ε c : ℝ) := extraCost q ε c (initialCap q c) + initialCap q c / ε
def adjusted (q ε p : ℝ) := charge ε p * exp (-(coefficient q p * fee q))

theorem nonnegative {q ε c : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (h : 0 ≤ c) :
    0 ≤ extra q ε c := by
  have a : 0 < 1-q^2 := by nlinarith
  have b : 0 ≤ initialCap q c := div_nonneg (by positivity) a.le
  unfold extra extraCost fee
  positivity

theorem select {q c : ℝ} (lo : 0 < q) (hi : q < 1) (above : q^2/(1-q^2)^2 < c) :
    ∃ p, 0 < p ∧ p < 1-q^2 ∧ 0 < coefficient q p ∧ coefficient q p < c := by
  have gap : 0 < 1-q^2 := by nlinarith
  have pos : 0 < 1+q^2 := by positivity
  have e (p : ℝ) : ReservoirLimit.rate q p = coefficient q p * (1+q^2) := by
    unfold ReservoirLimit.rate ReservoirLimit.theta coefficient
    rw [show 1 - 2*q^2/(1+q^2) = (1-q^2)/(1+q^2) by field_simp;ring]
    field_simp [gap.ne',pos.ne']
  have e₀ : coefficient q 0 = q^2/(1-q^2)^2 := by
    unfold coefficient
    rw [sub_zero]
    field_simp
  have big : ReservoirLimit.rate q 0 < c*(1+q^2) := by
    rw [e,e₀]
    exact mul_lt_mul_of_pos_right above pos
  obtain ⟨p,h,b,u,v⟩ := SuffixRate.choose lo hi big
  rw [e] at u v
  exact ⟨p,h,b,pos_of_mul_pos_left u pos.le,lt_of_mul_lt_mul_right v pos.le⟩

theorem trial {q p ε : ℝ} (lo : 0 < q) (hi : q < 1) (hp : 0 < p)
    (cap : p < 1-q^2) (ep : 0 < ε) {k T : ℕ} (pos : 0 < T)
    (sep : persists q ε k T) :
    T * log (adjusted q ε p*T) ≤ coefficient q p *
      (k*T*log 2 + extra q ε (log 2)*k + extra q ε 0) := by
  have g := SignHistory.run lo hi hp cap ep pos sep le_rfl le_rfl
  have l : last q p 0 / (1-q^2) = coefficient q p := by
    simp only [last,(rangePower lo hi hp cap 0).2.2,coefficient,zero_add,pow_one]
  rw [l,add_assoc (_+_)] at g
  have c : 0 < coefficient q p := div_pos (div_pos (by positivity)
    (by linarith : 0 < 1-p-q^2)) (by nlinarith)
  have lin : extra q ε (k*log 2) = (extra q ε (log 2) - extra q ε 0)*k + extra q ε 0 := by
    unfold extra extraCost initialCap
    ring
  have h := mul_nonneg c.le (mul_nonneg (nonnegative lo hi ep le_rfl) (Nat.cast_nonneg k))
  rw [adjusted,mul_right_comm,log_mul (by unfold ReadBlock.charge;positivity)
    (by positivity),log_exp]
  change _ ≤ coefficient q p * (_ + extra q ε (k*log 2)) at g
  rw [lin] at g
  linarith only [g,h]

end SignRate
#print axioms SignRate.nonnegative
#print axioms SignRate.select
#print axioms SignRate.trial
