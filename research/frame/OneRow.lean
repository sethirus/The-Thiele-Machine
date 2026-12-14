import AgeTable

/- With one row, after the first common tick the memory still present
   is a mixture of two noisy repetitions. A common store overwrites the
   weight. At the very last tick allow any event on the two outputs,
   including the wires due to be discarded. -/
noncomputable section
open Ages AgeTable
namespace OneRow

def tailWeight := (badFirst:ℝ)/20^15
def margin := 1 - 2*tailWeight
def transition (c : Option Bool) (a : ℝ) : ℝ :=
  match c with
  | some b => if b then 1 else 0
  | none => tailWeight + margin*a

def evolve (c : ℕ → Option Bool) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => transition (c n) (evolve c a n)

def read (a u v : ℝ) := (1-a)*u + a*v

theorem probabilities :
    init 0 (fun _ b => b) = badFirst ∧
    init 1 (fun _ b => b) + badFirst = 20^15 ∧
    0 < badFirst ∧ 2 * badFirst < 20^15 := by decide +kernel

theorem range : 0 < margin ∧ margin < 1 := by
  have p : 0 < (badFirst:ℝ) := by exact_mod_cast probabilities.2.2.1
  have u : 2 * (badFirst:ℝ) < 20^15 := by exact_mod_cast probabilities.2.2.2
  unfold margin tailWeight
  constructor <;> linarith

theorem contraction (c : ℕ → Option Bool) {a b : ℝ} (diff : |a-b| ≤ 1) (n : ℕ) :
    |evolve c a n - evolve c b n| ≤ margin^n := by
  induction n with
  | zero => simpa [evolve] using diff
  | succ n ih =>
    rw [evolve,evolve,pow_succ']
    cases c n with
    | some x =>
      simp only [transition,sub_self,abs_zero]
      exact mul_nonneg range.1.le (pow_nonneg range.1.le _)
    | none =>
      simp only [transition, add_sub_add_left_eq_sub, ← mul_sub,abs_mul,abs_of_pos range.1]
      exact mul_le_mul_of_nonneg_left ih range.1.le

theorem event (c : ℕ → Option Bool) {a b u v : ℝ}
    (diff : |a-b| ≤ 1) (test : |u-v| ≤ 1) (n : ℕ) :
    |read (evolve c a n) u v - read (evolve c b n) u v| ≤ margin^n := by
  unfold read
  rw [show (1-evolve c a n)*u + evolve c a n*v -
       ((1-evolve c b n)*u + evolve c b n*v) =
       (evolve c a n-evolve c b n)*(v-u) by ring,abs_mul, abs_sub_comm v u]
  exact (mul_le_of_le_one_right (abs_nonneg _) test).trans (contraction c diff n)

set_option maxRecDepth 4096
theorem powers : 1000 * (20^15)^500 < 9 * (20^15 + 25999*2*badFirst)^500 := by
  decide +kernel

theorem blocks (j k n d : ℕ) (nonzero : 0 < d) (lt : 2*d < 20^15) (size : j*k ≤ n)
    (exactPower : 1000 * (20^15)^k < 9 * (20^15 + j*2*d)^k) :
    (1 - 2*((d:ℝ)/20^15))^n < 9/1000 := by
  let tailWeight : ℝ := d/20^15
  let margin := 1-2*tailWeight
  have u : 2 * (d:ℝ) < 20^15 := by exact_mod_cast lt
  have z : 0 < tailWeight := by unfold tailWeight; positivity
  have nonneg : 0 ≤ margin := by unfold margin tailWeight; linarith
  have le : margin ≤ 1 := by unfold margin; linarith
  change margin^n < 9/1000
  have a : 0 < 1+2*tailWeight := by positivity
  have b : margin * (1+2*tailWeight) ≤ 1 := by
    unfold margin
    nlinarith [sq_nonneg tailWeight]
  have c := pow_le_pow_of_le_one nonneg le
    size
  refine lt_of_le_of_lt c ?_
  have e : margin ≤ 1/(1+2*tailWeight) := (le_div_iff₀ a).mpr b
  refine lt_of_le_of_lt (pow_le_pow_left₀ nonneg e _) ?_
  rw [one_div,inv_pow,pow_mul,inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
  have f := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*tailWeight by linarith) j
  have l : ((20:ℝ)^15 + j*2*d)/20^15 ≤ (1+2*tailWeight)^j := by
    refine le_trans ?_ f
    unfold tailWeight
    exact le_of_eq (by ring)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l k)
    (show (0:ℝ) ≤ 9 by norm_num))
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul]
  have v := (Nat.cast_lt (α := ℝ)).mpr exactPower
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] at v
  exact v

theorem thirteen : margin^12999998 < 9/1000 :=
  blocks 25999 500 12999998 badFirst probabilities.2.2.1 probabilities.2.2.2 (by decide) powers

theorem upper (c : ℕ → Option Bool) {a b u v : ℝ}
    (diff : |a-b| ≤ 1) (test : |u-v| ≤ 1) :
    |read (evolve c a 12999998) u v - read (evolve c b 12999998) u v| < 9/1000 :=
  (event c diff test 12999998).trans_lt thirteen

#print axioms probabilities
#print axioms range
#print axioms contraction
#print axioms event
#print axioms powers
#print axioms blocks
#print axioms thirteen
#print axioms upper
end OneRow
