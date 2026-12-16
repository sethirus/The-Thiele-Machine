import CollectiveTilt

/- Time runs backwards here. μ 0 is the law after the last wash.
   Each string records agreement with the side leading before that
   wash. Moving to a different pole between washes is legal. -/
noncomputable section
open Real Finset CollectiveRate CollectiveWash CollectiveTilt
namespace CollectiveWindow

variable {n m : ℕ} {q D G : ℝ}

def expect (μ : Word n → ℝ) (f : ℝ → ℝ) := ∑ x, μ x * f (excess x)

structure Window (n m : ℕ) (q D G : ℝ) where
  μ : ℕ → Word n → ℝ
  prepare : ℕ → Word n → Word n
  prob : ∀ i ≤ m, ∀ x, 0 ≤ μ i x
  total : ∀ i ≤ m, ∑ x, μ i x = 1
  leading : ∀ i < m, ∀ x, 0 ≤ excess (prepare i x)
  gain : ∀ i < m, ∀ x, excess (prepare i x) ≤ D →
    excess x ^ 2 + G ≤ excess (prepare i x) ^ 2
  wash : ∀ i < m, ∀ y, μ i y = ∑ x, μ (i+1) x * law q (prepare i x) y

theorem condition (w : Window n m q D G) {i : ℕ} (hi : i < m) (f : ℝ → ℝ) :
    expect (w.μ i) f = ∑ x, w.μ (i+1) x * mean q (w.prepare i x) f := by
  unfold expect mean
  simp_rw [w.wash i hi, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

def bound (q D G L : ℝ) (n m : ℕ) :=
  exp (m * residue q D n - (∑ i ∈ range m, price (q^2) i) * G) +
    m * exp (residue q D n - L * D^2)

theorem crossing (a : 0 < q) (b : q < 1) (hn : 0 < n)
    (hd : 0 ≤ D) (hg : 0 ≤ G) {L : ℝ}
    (low : ∀ i < m, L ≤ price (q^2) i) (small : residue q D n ≤ L*G)
    (w : Window n m q D G) :
    expect (w.μ 0) (test q 0) ≤ bound q D G L n m := by
  let r := residue q D n
  let err := exp (r - L * D^2)
  let f (i : ℕ) := exp (r - price (q^2) i * G)
  let p (i : ℕ) := expect (w.μ i) (test q i)
  have unitF (i : ℕ) (hi : i < m) : 0 ≤ f i ∧ f i ≤ 1 := by
    refine ⟨(exp_pos _).le, exp_le_one_iff.mpr (sub_nonpos.mpr ?_)⟩
    exact small.trans (mul_le_mul_of_nonneg_right (low i hi) hg)
  have step (i : ℕ) (hi : i < m) : p i ≤ f i * p (i+1) + err := by
    have localBound (x : Word n) :
        mean q (w.prepare i x) (test q i) ≤ f i * test q (i+1) (excess x) + err := by
      apply le_trans (tilt a b hn _ hd (w.leading i hi x) i)
      have hp := pos a b i
      rcases le_total (excess (w.prepare i x)) D with cut|cut
      · rw [min_eq_left cut]
        apply le_add_of_le_of_nonneg _ (exp_pos _).le
        unfold f
        rw [test, ← exp_add,exp_le_exp]
        change _ + r ≤ _
        linarith [mul_le_mul_of_nonneg_left (w.gain i hi x cut) hp.le]
      · rw [min_eq_right cut]
        apply le_add_of_nonneg_of_le
        · rw [test]
          exact mul_nonneg (unitF i hi).1 (exp_pos _).le
        unfold err
        rw [exp_le_exp]
        change _ + r ≤ _
        linarith [mul_le_mul_of_nonneg_right (low i hi) (sq_nonneg D)]
    unfold p
    rw [condition w hi]
    calc
      _ ≤ ∑ x, w.μ (i+1) x * (f i * test q (i+1) (excess x) + err) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (localBound x) (w.prob _ hi x)
      _ = _ := by
        simp_rw [mul_add, sum_add_distrib]
        rw [← sum_mul, w.total _ hi, one_mul, expect, mul_sum]
        congr 1
        apply sum_congr rfl
        intro x _
        ring
  have final : p m ≤ 1 := by
    apply le_trans _ (w.total m le_rfl).le
    apply sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (w.prob m le_rfl x)
    cases m with
    | zero => rw [test]; split <;> norm_num
    | succ j =>
      rw [test,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos a b j).le) (sq_nonneg _)
  have h := unrollFinite p f (exp_pos (r - L * D^2)).le m unitF step final
  unfold f at h
  rw [← Real.exp_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul] at h
  exact h

end CollectiveWindow
#print axioms CollectiveWindow.condition
#print axioms CollectiveWindow.crossing
