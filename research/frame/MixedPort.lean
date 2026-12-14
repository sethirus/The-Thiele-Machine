import Mathlib.Analysis.MeanInequalities

/- Reverse delivery in spectral coordinates. The two coordinates of the
   basis change may have different meanings. Only the row and column
   sums, and nonnegativity, enter the proof. -/
noncomputable section
open Real Finset
namespace MixedPort

variable {S F R : Type} [Fintype S] [Fintype F] [Fintype R]

theorem split {p : ℝ} (hp : 1 < p) (z w x : S → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) :
    ∑ i, z i * (w i)^p⁻¹ ≤
    (∑ i, z i * (x i)^(1/(1-p)))^(1-p⁻¹) *
    (∑ i, z i * (w i * x i))^p⁻¹ := by
  let v := 1/(1-p)
  have pp : 0 < p := by linarith
  have hn : 1-p ≠ 0 := by linarith
  have base : v + (1-v)*p⁻¹ = 0 := by unfold v; field_simp; ring
  have eq (i : S) :
      z i * x i^v * (w i * x i^(1-v))^p⁻¹ = z i * w i^p⁻¹ := by
    rw [mul_rpow (hw i) (rpow_nonneg (hx i).le _), ← rpow_mul (hx i).le]
    have id : (x i)^v * (x i)^((1-v)*p⁻¹) = 1 := by
      rw [← rpow_add (hx i), base, rpow_zero]
    linear_combination z i * w i^p⁻¹ * id
  have eq' (i : S) :
      z i * x i^v * ((w i * x i^(1-v))^p⁻¹)^p = z i * (w i*x i) := by
    rw [← rpow_mul (mul_nonneg (hw i) (rpow_nonneg (hx i).le _)),
        inv_mul_cancel₀ pp.ne', rpow_one]
    have id : (x i)^v * (x i)^(1-v) = x i := by
      rw [← rpow_add (hx i), add_sub_cancel, rpow_one]
    linear_combination z i * w i * id
  have h := Real.inner_le_weight_mul_Lp_of_nonneg univ hp.le
    (fun i => z i * x i^v) (fun i => (w i * x i^(1-v))^p⁻¹)
    (fun i => mul_nonneg (hz i) (rpow_nonneg (hx i).le _))
    (fun i => rpow_nonneg (mul_nonneg (hw i) (rpow_nonneg (hx i).le _)) _)
  simpa only [eq, eq'] using h

theorem rearrange {p A X Y : ℝ} (hp : 1 < p) (ha : 0 ≤ A)
    (hx : 0 ≤ X) (hy : 0 < Y)
    (h : A ≤ X^(1-p⁻¹) * Y^p⁻¹) :
    A^(1-1/(1-p)) * Y^(1/(1-p)) ≤ X := by
  let v := 1/(1-p)
  have pp : 0 < p := by linarith
  have hn : 1-p ≠ 0 := by linarith
  have neg : v < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have e : (1-p⁻¹)*(1-v) = 1 := by unfold v; field_simp; ring
  have f : p⁻¹*(1-v) + v = 0 := by unfold v; field_simp; ring
  have le := mul_le_mul_of_nonneg_right (rpow_le_rpow ha h (show 0 ≤ 1-v by linarith))
    (rpow_nonneg hy.le v)
  rw [mul_rpow (rpow_nonneg hx _) (rpow_nonneg hy.le _), ← rpow_mul hx, e,
      rpow_one, ← rpow_mul hy.le, mul_assoc X, ← rpow_add hy, f, rpow_zero, mul_one] at le
  exact le

def total (p : ℝ) (w : F → ℝ) := ∑ i, (w i)^p⁻¹

def take (z : F → R → S → ℝ) (w : F → ℝ) (x : S → ℝ) (j : R) :=
  ∑ i, ∑ k, z i j k * (w i * x k)

omit [Fintype R] in
theorem column {p : ℝ} (hp : 1 < p) (z : F → R → S → ℝ) (w : F → ℝ) (x : S → ℝ)
    (hz : ∀ i j k, 0 ≤ z i j k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ k, 0 < x k)
    (rows : ∀ i j, ∑ k, z i j k = 1) (j : R) (pos : 0 < take z w x j) :
    (total p w)^(1-1/(1-p)) * (take z w x j)^(1/(1-p)) ≤
      ∑ i, ∑ k, z i j k * (x k)^(1/(1-p)) := by
  apply rearrange hp _ _ pos
  · have h := split hp (fun a : F × S => z a.1 j a.2)
      (fun a => w a.1) (fun a => x a.2)
      (fun a => hz _ _ _) (fun a => hw _) (fun a => hx _)
    simpa only [Fintype.sum_prod_type, ← sum_mul, rows, one_mul, total, take] using h
  · exact sum_nonneg fun i _ => rpow_nonneg (hw i) _
  · exact sum_nonneg fun i _ => sum_nonneg fun k _ =>
      mul_nonneg (hz i j k) (rpow_nonneg (hx k).le _)

theorem bound {p : ℝ} (hp : 1 < p) (z : F → R → S → ℝ) (w : F → ℝ) (x : S → ℝ)
    (hz : ∀ i j k, 0 ≤ z i j k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ k, 0 < x k)
    (rows : ∀ i j, ∑ k, z i j k = 1) (cols : ∀ k, ∑ j, ∑ i, z i j k = 1)
    (pos : ∀ j, 0 < take z w x j) :
    (total p w)^(1-1/(1-p)) * (∑ j, (take z w x j)^(1/(1-p))) ≤
      ∑ k, (x k)^(1/(1-p)) := by
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => column hp z w x hz hw hx rows j (pos j))).trans_eq ?_
  rw [show (∑ j, ∑ i, ∑ k, z i j k * x k ^ (1/(1-p))) =
      ∑ a : R × F, ∑ k, z a.2 a.1 k * x k ^ (1/(1-p)) from
      (Fintype.sum_prod_type (fun a : R × F => ∑ k, z a.2 a.1 k * x k ^ (1/(1-p)))).symm, sum_comm]
  simp only [Fintype.sum_prod_type, ← sum_mul, cols, one_mul]

-- Test on a diagonal basis with one retained coordinate. A universal
-- multiplier cannot be any larger, even when some w are zero.
def test (p t : ℝ) (w : F → ℝ) (i : F) : ℝ :=
  if w i = 0 then t^(1-p) else (w i)^(p⁻¹-1)

theorem attain {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ i, 0 < test p t w i) ∧ (∑ i, w i * test p t w i) = total p w ∧
      (∑ i, (test p t w i)^(1/(1-p))) ≤ total p w + (Fintype.card F : ℝ) * t := by
  have pp : 0 < p := by linarith
  have hn : 1-p ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold test
    split
    · exact rpow_pos_of_pos ht _
    · exact rpow_pos_of_pos (lt_of_le_of_ne (hw i) (Ne.symm (by assumption))) _
  · apply sum_congr rfl
    intro i _
    unfold test
    split
    · rename_i h
      rw [h, zero_mul, zero_rpow (by positivity)]
    · rename_i h
      rw [rpow_sub (lt_of_le_of_ne (hw i) (Ne.symm h)), rpow_one]
      field_simp
  · rw [total, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold test
    split
    · rename_i h
      rw [h, zero_rpow (by positivity), ← rpow_mul ht.le, mul_one_div_cancel hn, rpow_one, zero_add]
    · rw [← rpow_mul (hw i), show (p⁻¹-1)*(1/(1-p)) = p⁻¹ by field_simp]
      exact le_add_of_nonneg_right ht.le

theorem sharp {p K : ℝ} (hp : 1 < p) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < total p w)
    (universal : ∀ x : F → ℝ, (∀ i, 0 < x i) →
      K * (∑ i, w i * x i)^(1/(1-p)) ≤ ∑ i, (x i)^(1/(1-p))) :
    K ≤ (total p w)^(1-1/(1-p)) := by
  by_contra! wrong
  let v := 1/(1-p)
  have gap : 0 < K * (total p w)^v - total p w := by
    have lt := mul_lt_mul_of_pos_right wrong (rpow_pos_of_pos pos v)
    change (total p w)^(1-v) * _ < _ at lt
    rw [← rpow_add pos, sub_add_cancel, rpow_one] at lt
    exact sub_pos.mpr lt
  let t := (K * (total p w)^v - total p w) / ((Fintype.card F : ℝ) + 1)
  have ht : 0 < t := div_pos gap (by positivity)
  obtain ⟨live, sum, limit⟩ := attain hp ht w hw
  have h := (universal _ live).trans limit
  rw [sum] at h
  change K * (total p w)^v ≤ total p w + _ at h
  have eq : t * ((Fintype.card F : ℝ) + 1) = K * (total p w)^v - total p w :=
    div_mul_cancel₀ _ (by positivity)
  linarith

-- Convert the inequality between sums to a loss in the log power mean.
theorem reading {p A m n X Y : ℝ} (hp : 1 < p) (ha : 0 < A)
    (hm : 0 < m) (hn : 0 < n) (hx : 0 < X) (hy : 0 < Y)
    (h : A^(1-1/(1-p)) * Y ≤ X) :
    log (X/(m*n)) / (1/(1-p)) -
      (p-1)*(log m - (1-1/(1-p))*log A) ≤ log (Y/n) / (1/(1-p)) := by
  have pos := log_le_log (mul_pos (rpow_pos_of_pos ha _) hy) h
  rw [log_mul (rpow_pos_of_pos ha _).ne' hy.ne', log_rpow ha] at pos
  rw [log_div hx.ne' (mul_pos hm hn).ne', log_mul hm.ne' hn.ne',
      log_div hy.ne' hn.ne', div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
  linarith [mul_le_mul_of_nonneg_left pos (show 0 ≤ p-1 by linarith)]

-- Restricting the witness to valid strictly positive effects costs nothing.
theorem lamp {p K : ℝ} (hp : 1 < p) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < total p w)
    (universal : ∀ x : F → ℝ, (∀ i, 0 < x i) → (∀ i, x i ≤ 1) →
      K * (∑ i, w i * x i)^(1/(1-p)) ≤ ∑ i, (x i)^(1/(1-p))) :
    K ≤ (total p w)^(1-1/(1-p)) := by
  apply sharp hp w hw pos
  intro x hx
  let c := (1 + ∑ i, x i)⁻¹
  have hc : 0 < c := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg (fun i _ => (hx i).le)))
  have bound (i : F) : c * x i ≤ 1 := by
    rw [show c = (1 + ∑ j, x j)⁻¹ from rfl, inv_mul_le_iff₀ (by
      have := inv_pos.mp hc; exact this), mul_one]
    linarith [single_le_sum (f := x) (fun j _ => (hx j).le) (mem_univ i)]
  have h := universal (fun i => c * x i) (fun i => mul_pos hc (hx i)) bound
  have scaled (i : F) : w i * (c*x i) = c * (w i*x i) := by ring
  have xx (i : F) : (c*x i)^(1/(1-p)) = c^(1/(1-p)) * (x i)^(1/(1-p)) :=
    mul_rpow hc.le (hx i).le
  simp only [scaled, xx, ← mul_sum] at h
  rw [mul_rpow hc.le (sum_nonneg (fun i _ => mul_nonneg (hw i) (hx i).le)),
      mul_left_comm K] at h
  exact le_of_mul_le_mul_left h (rpow_pos_of_pos hc _)

-- The normalizing power sum is positive for any probability law.
theorem probability (p : ℝ) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    0 < total p w := by
  have some : ∃ i, 0 < w i := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨i, hi⟩ := some
  exact sum_pos' (fun l _ => rpow_nonneg (hw l) _) ⟨i, mem_univ _, rpow_pos_of_pos hi _⟩

#print axioms probability
#print axioms lamp
#print axioms split
#print axioms rearrange
#print axioms column
#print axioms bound
#print axioms attain
#print axioms sharp
#print axioms reading
end MixedPort
