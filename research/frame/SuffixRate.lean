import ReservoirLimit

/- The inverse step for a uniform memory depth. The input is an estimate on
   distinguishable histories. No optimal circuit or maximizing history is needed. -/
noncomputable section
open Real
namespace SuffixRate
open ReservoirLimit

def overhead (A C b d : ℝ) :=
  max (-log (C * log 2)) (log 2 + C * (b + d) - log A)

-- k is the number of fresh wires per tick. T is any separating suffix length.
-- The bound on T+1 includes the first length where separation can fail.
theorem successor {k T A C b d : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ha : 0 < A) (hc : 0 < C) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : T * log (A*T) ≤ C * (k*T*log 2 + b*k + d)) :
    log (T+1) ≤ C * log 2 * k + overhead A C b d := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have kp : 0 < k := by linarith
  -- In the short case compare T+1 with twice the fresh supply.
  by_cases mid : T < k
  · have cl : 0 < C * log 2 := mul_pos hc hl
    have small := log_le_sub_one_of_pos (mul_pos cl kp)
    rw [log_mul cl.ne' kp.ne'] at small
    have le : -log (C * log 2) ≤ overhead A C b d := le_max_left _ _
    have twice : log (T+1) ≤ log (2*k) := log_le_log (by linarith) (by linarith)
    rw [log_mul (by norm_num) kp.ne'] at twice
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  · have tp : 0 < T := by linarith
    have extra : b*k + d ≤ (b+d)*T := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt mid) hb,
        mul_le_mul_of_nonneg_left (show 1 ≤ T by linarith) hd]
    have whole : log (A*T) ≤ C * log 2 * k + C * (b+d) := by
      apply le_of_mul_le_mul_left _ tp
      linarith [mul_le_mul_of_nonneg_left extra hc.le]
    rw [log_mul ha.ne' tp.ne'] at whole
    have twice : log (T+1) ≤ log (2*T) := log_le_log (by linarith) (by linarith)
    rw [log_mul (by norm_num) tp.ne'] at twice
    have le : log 2 + C * (b + d) - log A ≤ overhead A C b d := le_max_right _ _
    linarith

-- Pick a single positive p for the target rate, before seeing k or the machine.
theorem choose {q c : ℝ} (lo : 0 < q) (hi : q < 1) (above : rate q 0 < c) :
    ∃ p, 0 < p ∧ p < 1-q^2 ∧ 0 < rate q p ∧ rate q p < c := by
  obtain ⟨δ, pos, close⟩ := Metric.continuousAt_iff.mp
    (ReservoirLimit.continuous lo hi) (c - rate q 0) (by linarith)
  obtain ⟨p, hp, lt⟩ := exists_between (lt_min pos (show 0 < 1-q^2 by nlinarith))
  obtain ⟨small, cap⟩ := lt_min_iff.mp lt
  have err := close (show dist p 0 < δ by simpa [Real.dist_eq, abs_of_pos hp])
  rw [Real.dist_eq, abs_lt] at err
  have t := (admissible lo hi hp cap).1
  have den : 0 < 1-p-q^2 := by linarith
  refine ⟨p, hp, cap, ?_, by linarith [err.2]⟩
  exact div_pos (div_pos (by positivity) den) (sub_pos.mpr t)

-- If W exceeds T there is a pair still distinguishable after T steps.
-- a, b, d may depend on p and the fixed noise and tolerance. They cannot
-- depend on k, T, architecture, initial pair or the number of other wires.
theorem uniform {q c : ℝ} (lo : 0 < q) (hi : q < 1) (above : rate q 0 < c)
    (a b d : ℝ → ℝ)
    (valid : ∀ p, 0 < p → p < 1-q^2 → 0 < a p ∧ 0 ≤ b p ∧ 0 ≤ d p) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ W : ℕ, 0 < W →
      (∀ T : ℕ, 0 < T → T < W → ∀ p, 0 < p → p < 1-q^2 →
        T * log (a p * T) ≤ rate q p * (k*T*log 2 + b p*k + d p)) →
      log W / log 2 / k ≤ c := by
  obtain ⟨p, pos, cap, hc, gap⟩ := choose lo hi above
  obtain ⟨ha, hb, hd⟩ := valid p pos cap
  have hl : 0 < log 2 := log_pos (by norm_num)
  have den : 0 < (c - rate q p) * log 2 := mul_pos (sub_pos.mpr gap) hl
  obtain ⟨N, big⟩ := exists_nat_gt (overhead (a p) (rate q p) (b p) (d p) /
    ((c - rate q p) * log 2))
  refine ⟨N+1, ?_⟩
  intro k hk W posW h
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : 0 < (k : ℝ) := by linarith
  have margin := (div_lt_iff₀ den).mp
    (big.trans_le (show (N : ℝ) ≤ k by exact_mod_cast (show N ≤ k by omega)))
  cases W with
  | zero => omega
  | succ T =>
    have input : (T : ℝ) * log (a p * T) ≤
        rate q p * ((k : ℝ)*T*log 2 + b p*k + d p) := by
      by_cases t : 0 < T
      · exact h T t (Nat.lt_succ_self T) p pos cap
      · rw [show T = 0 by omega]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
        exact mul_nonneg hc.le (add_nonneg (mul_nonneg hb kp.le) hd)
    have result := successor k1 (Nat.cast_nonneg T) ha hc hb hd input
    rw [Nat.cast_succ, div_le_iff₀ kp, div_le_iff₀ hl]
    linarith

#print axioms successor
#print axioms choose
#print axioms uniform
end SuffixRate
