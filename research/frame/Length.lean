import Majority

/- The exact least odd length, including a vote of one. -/
open Real Majority
namespace Length
noncomputable section

def need (p ε : ℝ) (t : ℕ) := log ((t:ℝ)/ε) / -log (base p)

theorem threshold {p ε : ℝ} (hp : 0 < p) (half : p < 1/2) (pos : 0 < ε)
    {t : ℕ} (tp : 0 < t) (l : ℕ) :
    (base p)^l ≤ ε/t ↔ need p ε t ≤ l := by
  obtain ⟨bp,bl⟩ := base_range hp half
  have d : 0 < -log (base p) := neg_pos.mpr (log_neg bp bl)
  have tp' : 0 < (t:ℝ) := by exact_mod_cast tp
  rw [← log_le_log_iff (pow_pos bp _) (div_pos pos tp'), log_pow, log_div pos.ne' tp'.ne',
    need,div_le_iff₀ d,log_div tp'.ne' pos.ne',mul_neg]
  constructor <;> intro h <;> linarith

theorem roundUp {x : ℝ} (xp : 0 < x) :
    ∃ l : ℕ, Odd l ∧ x ≤ (l:ℝ) ∧ (l:ℝ) < x+2 ∧
      ∀ i : ℕ, Odd i → x ≤ (i:ℝ) → l ≤ i := by
  let k := ⌈(x-1)/2⌉₊
  have a : (x-1)/2 ≤ (k:ℝ) := Nat.le_ceil _
  refine ⟨2*k+1,⟨k,rfl⟩,?_,?_,?_⟩
  · push_cast; linarith
  · push_cast
    by_cases h : 1 ≤ x
    · have b : (k:ℝ) < (x-1)/2+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    · have b : k = 0 := Nat.ceil_eq_zero.mpr (by linarith)
      rw [b,Nat.cast_zero]
      linarith
  · rintro i ⟨j,rfl⟩ h
    push_cast at h
    have eq : k ≤ j := Nat.ceil_le.mpr (by linarith)
    omega

theorem choose {p ε : ℝ} (hp : 0 < p) (half : p < 1/2) (pos : 0 < ε) (small : ε < 1)
    {t : ℕ} (tp : 0 < t) :
    ∃ l : ℕ, Odd l ∧ (base p)^l ≤ ε/t ∧ (l:ℝ) < need p ε t + 2 ∧
      (∀ i : ℕ, Odd i → (base p)^i ≤ ε/t → l ≤ i) ∧
      t * failure p l ≤ ε := by
  obtain ⟨bp,bl⟩ := base_range hp half
  have d : 0 < -log (base p) := neg_pos.mpr (log_neg bp bl)
  have one : (1:ℝ) ≤ t := by exact_mod_cast tp
  have tp' : 0 < (t:ℝ) := by positivity
  have lt : 1 < (t:ℝ)/ε := (one_lt_div pos).mpr (by linarith)
  obtain ⟨l,o,h,cap,minimal⟩ := roundUp (show 0 < need p ε t from div_pos (log_pos lt) d)
  have ok := (threshold hp half pos tp l).mpr h
  refine ⟨l,o,ok,cap,fun i hi q => minimal i hi ((threshold hp half pos tp i).mp q),?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ tp').mp ((Majority.tail hp half l).trans ok)

#print axioms threshold
#print axioms roundUp
#print axioms choose
end
end Length
