import BackwardsRead
import AgeSeries

/- Choose a finite block first, then one strictly positive test power.
   No reverse estimate is used at the limiting power zero. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace BlockRate

def weight (a p : ℝ) (j : ℕ) := a^(j+1)/(1-p-a^(j+1))
def slope (a p R : ℝ) (l : ℕ) :=
  (∑ j ∈ range l, weight a p j) + weight a p (l-1) * R

theorem select {a c : ℝ} (lo : 0 < a) (hi : a < 1) (R : ℝ)
    (target : (∑' j, AgeSeries.term a j) < c) :
    ∃ l : ℕ, 0 < l ∧ ∃ p, 0 < p ∧ p < 1-a ∧ slope a p R l < c := by
  have summ := AgeSeries.summable lo hi
  have sums := summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have final := sums.add (summ.tendsto_atTop_zero.mul_const R)
  rw [zero_mul,add_zero] at final
  obtain ⟨m,h⟩ := (final.eventually_lt_const target).exists
  have atzero : slope a 0 R (m+1) < c := by
    simpa [slope, weight, Function.comp_def, AgeSeries.term] using h
  have each (j : ℕ) : ContinuousAt (fun p => weight a p j) 0 := by
    have ne : 1 - (0:ℝ) - a^(j+1) ≠ 0 := by
      linarith [AgeFlips.less lo hi j]
    exact continuousAt_const.div (by fun_prop) ne
  have cont : ContinuousAt (fun p => slope a p R (m+1)) 0 :=
    (tendsto_finset_sum (range (m+1)) (fun j _ => (each j).tendsto)).add
      ((each _).tendsto.mul_const _)
  obtain ⟨δ,dpos,d⟩ := Metric.continuousAt_iff.mp cont (c-slope a 0 R (m+1)) (by linarith)
  obtain ⟨p,hp,v⟩ := exists_between (lt_min dpos (sub_pos.mpr hi))
  obtain ⟨small,cap⟩ := lt_min_iff.mp v
  have gap := d (show dist p 0 < δ by simpa [Real.dist_eq, abs_of_pos hp])
  rw [Real.dist_eq,abs_lt] at gap
  exact ⟨m+1, by omega, p,hp,cap, by linarith [gap.2]⟩

def trial (a R : ℝ) (H : ℝ → ℕ → ℝ) (k W : ℕ) :=
  ∀ l : ℕ, 0 < l → ∀ p, 0 < p → p < 1-a →
    ∃ J : ℕ, W ≤ (J+1)*l ∧
      (0 < J → log J / log 2 ≤ k * slope a p R l + H p l)

theorem uniform {a c : ℝ} (lo : 0 < a) (hi : a < 1) (R : ℝ) (H : ℝ → ℕ → ℝ)
    (target : (∑' j, AgeSeries.term a j) < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ W : ℕ, 0 < W → trial a R H k W →
      log W / log 2 / k ≤ c := by
  obtain ⟨l,lp,p,hp,cap,under⟩ := select lo hi R target
  have cp : 0 < c := lt_of_le_of_lt (tsum_nonneg (fun j => div_nonneg
    (by positivity) (sub_nonneg.mpr (AgeFlips.less lo hi j).le))) target
  have pos : (0:ℝ) < log 2 := log_pos (by norm_num)
  have lpos : 0 < (l : ℝ) := by exact_mod_cast lp
  obtain ⟨N, n⟩ := exists_nat_gt (max ((log l / log 2) / c)
    ((1 + log l / log 2 + H p l)/(c - slope a p R l)))
  refine ⟨N+1, fun k hk W w h => ?_⟩
  have big := n.trans_le (show (N : ℝ) ≤ k by exact_mod_cast (show N ≤ k by omega))
  obtain ⟨m,b⟩ := max_lt_iff.mp big
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨J,j,z⟩ := h l lp p hp cap
  rw [div_le_iff₀ kp]
  by_cases good : 0 < J
  · have jp : 0 < (J : ℝ) := by exact_mod_cast good
    have d : (W : ℝ) ≤ 2 * J * l := by
      exact_mod_cast j.trans (Nat.mul_le_mul_right l (show J + 1 ≤ 2 * J by omega))
    have r := log_le_log (show 0 < (W:ℝ) by positivity) d
    rw [log_mul (by positivity) lpos.ne',log_mul (by norm_num) jp.ne'] at r
    have t := div_le_div_of_nonneg_right r pos.le
    rw [add_div,add_div,div_self pos.ne'] at t
    linarith [z good, (div_lt_iff₀ (sub_pos.mpr under)).mp b]
  · have u : W ≤ l := by simpa [show J = 0 by omega] using j
    have t := log_le_log (show 0 < (W:ℝ) by positivity) (show (W:ℝ) ≤ l by exact_mod_cast u)
    exact (div_le_div_of_nonneg_right t pos.le).trans
      (((div_lt_iff₀ cp).mp m).le.trans_eq (mul_comm _ _))

/- Supply the trial premise from the actual block charges, including
   a possibly empty set of complete blocks and a trailing partial block. -/
theorem counted {a R : ℝ} {D : ℝ → ℕ → ℝ} {k W : ℕ}
    {ε : ℝ} (ep : 0 < ε)
    (play : ∀ l : ℕ, 0 < l → ∀ p, 0 < p → p < 1-a →
      ∃ (J : ℕ) (d w : ℕ → ℝ), W ≤ (J+1)*l ∧ d 0 ≤ 1 ∧ 0 ≤ d J ∧
        (∀ i < J, ε * (2:ℝ)^(-1/p) * exp (-w i) ≤ d i - d (i+1)) ∧
        ∑ i ∈ range J, w i ≤ J * ((k * slope a p R l) * log 2 + D p l)) :
    trial a R (fun p l => (D p l - log ε) / log 2 + 1/p) k W := by
  intro l lp p hp cap
  obtain ⟨J,d,w,room,start,last,loss,bill⟩ := play l lp p hp cap
  refine ⟨J,room,fun pos => ?_⟩
  have jp : (0:ℝ) < J := by positivity
  have bound := (BackwardsRead.blocks J pos d w (by positivity) start last loss).trans bill
  have e := le_of_mul_le_mul_left bound jp
  have ln : 0 < log 2 := log_pos (by norm_num)
  rw [log_mul (by positivity) jp.ne', log_mul ep.ne' (by positivity), log_rpow (by norm_num),
    neg_div] at e
  rw [div_le_iff₀ ln,add_mul,add_mul,div_mul_cancel₀ _ ln.ne']
  linarith

end BlockRate
#print axioms BlockRate.select
#print axioms BlockRate.uniform
#print axioms BlockRate.counted
