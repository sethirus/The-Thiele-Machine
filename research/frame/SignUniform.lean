import SignRate

/- One cutoff for every system size, both pasts and every sequence of
   allowed deliveries. No use of the smaller block-series ceiling. -/
noncomputable section
open Real SignHistory SignRate SuffixRate
namespace SignUniform

theorem uniform {q ε c : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (above : q^2/(1-q^2)^2 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ W : ℕ, 0 < W →
      (∀ T : ℕ, 0 < T → T < W → persists q ε k T) →
      log W / log 2 / k ≤ c := by
  obtain ⟨p,hp,cap,hc,gap⟩ := SignRate.select lo hi above
  have ha : 0 < adjusted q ε p := by unfold adjusted ReadBlock.charge; positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := nonnegative lo hi ep hl.le
  have hd := nonnegative lo hi ep (le_refl (0:ℝ))
  have den : 0 < (c - coefficient q p)*log 2 := mul_pos (sub_pos.mpr gap) hl
  obtain ⟨N,big⟩ := exists_nat_gt (overhead (adjusted q ε p) (coefficient q p)
    (extra q ε (log 2)) (extra q ε 0) / ((c - coefficient q p)*log 2))
  refine ⟨N+1,?_⟩
  intro k hk W posW h
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  have margin := (div_lt_iff₀ den).mp
    (big.trans_le (show (N:ℝ) ≤ k by exact_mod_cast (show N ≤ k by omega)))
  cases W with
  | zero => omega
  | succ T =>
    have input : (T:ℝ)*log (adjusted q ε p*T) ≤ coefficient q p *
        (k*T*log 2 + extra q ε (log 2)*k + extra q ε 0) := by
      by_cases t : 0 < T
      · exact SignRate.trial lo hi hp cap ep t (h T t (Nat.lt_succ_self T))
      · rw [show T = 0 by omega]
        simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add]
        exact mul_nonneg hc.le (add_nonneg (mul_nonneg hb kp.le) hd)
    have result := successor k1 (Nat.cast_nonneg T) ha hc hb hd input
    rw [Nat.cast_succ,div_le_iff₀ kp,div_le_iff₀ hl]
    linarith

end SignUniform
#print axioms SignUniform.uniform
