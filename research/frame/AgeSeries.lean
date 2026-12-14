import AgeDepth

/- Pass from machines of finite depth to the bound obtained by
   optimizing their sizes. The upper coefficient is a separate series
   measured in bits, while the voting rate uses natural logarithms. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AgeSeries

variable {a q ε : ℝ}

def term (a : ℝ) (n : ℕ) := a^(n+1)/(1-a^(n+1))
def major (a : ℝ) (n : ℕ) := (a/(1-a))*a^n
def gain (q : ℝ) (n : ℕ) := AgeRate.alpha (q^(n+1))

theorem dominates (lo : 0 < a) (hi : a < 1) (n : ℕ) : term a n ≤ major a n := by
  have e : a^(n+1) ≤ a := by
    simpa using pow_le_pow_of_le_one lo.le hi.le (show 1 ≤ n+1 by omega)
  refine le_trans (div_le_div_of_nonneg_left (pow_nonneg lo.le (n+1))
    (sub_pos.mpr hi) (sub_le_sub_left e 1)) ?_
  unfold major
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem summable (lo : 0 < a) (hi : a < 1) : Summable (term a) := by
  have h := (summable_geometric_of_lt_one lo.le hi).mul_left (a/(1-a))
  refine Summable.of_nonneg_of_le ?_ (dominates lo hi) h
  intro n
  exact div_nonneg (by positivity) (sub_nonneg.mpr (AgeFlips.less lo hi n).le)

theorem improves (lo : 0 < a) (hi : a < 1) :
    ∑' n, term a n < a/(1-a)^2 := by
  have strict : term a 1 < major a 1 := by
    have e : a^2 < a := by nlinarith
    have t := div_lt_div_of_pos_left (show 0 < a^2 by positivity)
      (sub_pos.mpr hi) (sub_lt_sub_left e (1:ℝ))
    refine t.trans_eq ?_
    unfold major
    ring
  have up : Summable (major a) :=
    (summable_geometric_of_lt_one lo.le hi).mul_left (a/(1-a))
  refine ((summable lo hi).tsum_lt_tsum (dominates lo hi) strict up).trans_eq ?_
  unfold major
  rw [tsum_mul_left,tsum_geometric_of_lt_one lo.le hi]
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc]

theorem compare (lo : 0 < q) (hi : q < 1) (n : ℕ) :
    gain q n ≤ term (q^2) n / 2 := by
  have p : 0 < 1-(q^2)^(n+1) := sub_pos.mpr (AgeFlips.less (by positivity) (by nlinarith) n)
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at e
  unfold gain AgeRate.alpha term
  rw [show (q^(n+1))^2 = (q^2)^(n+1) by rw [← pow_mul, Nat.mul_comm, pow_mul]]
  have t : (1-(q^2)^(n+1))⁻¹ - 1 = (q^2)^(n+1)/(1-(q^2)^(n+1)) := by
    field_simp
    ring
  rw [t] at e
  linarith

theorem finite_rate (lo : 0 < q) (hi : q < 1) : Summable (gain q) := by
  refine Summable.of_nonneg_of_le (fun n =>
    (AgeRate.positive (by positivity : 0 < q^(n+1)) (AgeFlips.less lo hi n)).le)
    (compare lo hi) ?_
  exact (summable (by positivity : 0 < q^2) (by nlinarith)).div_const 2

theorem limit (lo : 0 < q) (hi : q < 1) :
    Tendsto (AgeVotes.rate q) atTop (𝓝 (∑' n, gain q n)) := by
  have h := (finite_rate lo hi).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have eq : AgeVotes.rate q = fun d => ∑ j ∈ range (d+1), gain q j := by
    funext d
    exact Fin.sum_univ_eq_sum_range (gain q) (d+1)
  rw [eq]
  exact h

theorem achieve (lo : 0 < q) (hi : q < 1) (cap : ε < 1) {z : ℝ}
    (hz : 0 ≤ z) (under : z < ∑' n, gain q n) :
    ∃ d K : ℕ, ∀ k ≥ K, Odd (AgeDepth.length k) ∧ AgeDepth.length k+2 ≤ k ∧
      k ≤ AgeDepth.length k+3 ∧ ∃ L : ℕ, 0 < L ∧ z < log ((L:ℝ)+1) / k ∧
        AgeDepth.separates q ε d k L := by
  obtain ⟨d,hd⟩ := ((limit lo hi).eventually_const_lt under).exists
  exact ⟨d,AgeDepth.achievable lo hi cap d hz hd⟩

#print axioms summable
#print axioms improves
#print axioms compare
#print axioms finite_rate
#print axioms limit
#print axioms achieve
end AgeSeries
