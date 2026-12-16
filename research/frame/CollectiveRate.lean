import AgeSeries

/- The lower premise is the authors' equation (5), with an explicit
   hypothesis about its coefficient. This proves the comparison, not
   the existence of the collective code. -/
noncomputable section
open Real Filter
open scoped Topology
namespace CollectiveRate

def rate (W : ℕ → ℕ) (k : ℕ) := log (W k) / log 2 / k

theorem meet {W : ℕ → ℕ} {κ : ℕ → ℝ} {ε L : ℝ}
    (small : ε < 1)
    (scale : Tendsto (fun k : ℕ => κ k / k) atTop (𝓝 (log 2)))
    (floor : ∀ᶠ k in atTop, (1-ε) * exp (κ k * L) ≤ (W k : ℝ) + 1)
    (ceiling : ∀ c : ℝ, L < c → ∀ᶠ k in atTop, rate W k ≤ c) :
    Tendsto (rate W) atTop (𝓝 L) := by
  have z : 0 < 1-ε := by linarith
  have l : 0 < log 2 := log_pos (by norm_num)
  have vanishes : Tendsto (fun k : ℕ => (log (1-ε) - log 2) / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have down : Tendsto (fun k : ℕ =>
      ((log (1-ε) - log 2) / (k:ℝ) + κ k / k * L) / log 2) atTop (𝓝 L) := by
    simpa only [zero_add, mul_div_cancel_left₀ _ l.ne'] using
      (vanishes.add (scale.mul_const L)).div_const (log 2)
  have lower : ∀ᶠ k : ℕ in atTop,
      ((log (1-ε) - log 2) / (k:ℝ) + κ k / k * L) / log 2 ≤ rate W k := by
    filter_upwards [floor] with k h
    have le := Real.log_le_log (mul_pos z (exp_pos _)) h
    rw [log_mul z.ne' (exp_pos _).ne', log_exp] at le
    have a : log ((W k:ℝ)+1) ≤ log 2 + log (W k) := by
      by_cases e : W k = 0
      · simpa [e] using l.le
      have p : (1:ℝ) ≤ W k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
      rw [← log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have t : log (1-ε) - log 2 + κ k * L ≤ log (W k) := by linarith
    have v := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right t l.le)
      (Nat.cast_nonneg (α:=ℝ) k)
    unfold rate
    convert v using 1
    ring
  apply tendsto_order.2
  constructor
  · intro c h
    filter_upwards [lower, down.eventually (lt_mem_nhds h)] with k b a
    exact lt_of_lt_of_le a b
  · intro c h
    obtain ⟨d,h1,h2⟩ := exists_between h
    filter_upwards [ceiling d h1] with k b
    exact lt_of_le_of_lt b h2

/- Pass one more wash backwards. The residual probability is additive. -/
theorem unroll (p f : ℕ → ℝ) {err : ℝ} (ge : 0 ≤ err)
    (unit : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (step : ∀ i, p i ≤ f i * p (i+1) + err)
    (m : ℕ) (endBound : p m ≤ 1) :
    p 0 ≤ (∏ i ∈ Finset.range m, f i) + m * err := by
  have aux (j : ℕ) : p 0 ≤ (∏ i ∈ Finset.range j, f i) * p j + j * err := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lo : 0 ≤ ∏ i ∈ Finset.range j, f i := Finset.prod_nonneg fun i _ => (unit i).1
      have hi : (∏ i ∈ Finset.range j, f i) ≤ 1 :=
        Finset.prod_le_one (fun i _ => (unit i).1) (fun i _ => (unit i).2)
      rw [Finset.prod_range_succ, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (step j) lo, mul_le_mul_of_nonneg_right hi ge]
  have lo : 0 ≤ ∏ i ∈ Finset.range m, f i := Finset.prod_nonneg fun i _ => (unit i).1
  linarith [aux m, mul_le_mul_of_nonneg_left endBound lo]

def price (a : ℝ) (j : ℕ) := AgeSeries.term a j / 2

theorem next {a : ℝ} (lo : 0 < a) (hi : a < 1) (j : ℕ) :
    price a j * a / (1 + 2 * price a j * (1-a)) = price a (j+1) := by
  have h := AgeFlips.less lo hi j
  have h' := AgeFlips.less lo hi (j+1)
  have e : 0 < 1 - a^(j+1) := sub_pos.mpr h
  have e' : 0 < 1 - a^(j+1+1) := sub_pos.mpr h'
  have d : 0 < 1 + 2 * price a j * (1-a) := by
    unfold price AgeSeries.term
    have : 0 < 1-a := sub_pos.mpr hi
    positivity
  rw [div_eq_iff d.ne']
  unfold price AgeSeries.term
  field_simp
  ring

theorem tangent (X t A : ℝ) (ha : 0 < A) :
    exp (-A*X^2) ≤ exp (-t*X + t^2/(4*A)) := by
  rw [exp_le_exp, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*A*X-t)]

theorem exponent (A q Z z : ℝ) (ha : 0 < A) (hq : 0 < q)
    (hi : q < 1) (hz : 0 ≤ Z) (cap : Z ≤ z) :
    let t := 2*A*q*Z/(1+2*A*(1-q^2));
    -t*q*z + (1-q^2)*t^2/2 + t^2/(4*A) ≤
      -(A*q^2/(1+2*A*(1-q^2)))*Z^2 := by
  have h : 0 < 1-q^2 := by nlinarith
  have d : 0 < 1+2*A*(1-q^2) := by positivity
  intro t
  have nt : 0 ≤ t*q := by unfold t; positivity
  have e : -t*q*Z + (1-q^2)*t^2/2 + t^2/(4*A) =
      -(A*q^2/(1+2*A*(1-q^2)))*Z^2 := by
    unfold t
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left cap nt]

end CollectiveRate
#print axioms CollectiveRate.meet
#print axioms CollectiveRate.unroll
#print axioms CollectiveRate.next
#print axioms CollectiveRate.tangent
#print axioms CollectiveRate.exponent
