import CollectiveWash

/- j=0 tests a change of majority. For j>0 only the size of the
   margin matters, so a reversal on an earlier day is allowed. -/
noncomputable section
open Real Finset CollectiveRate CollectiveWash
namespace CollectiveTilt

def test (q : ℝ) : ℕ → ℝ → ℝ
  | 0, y => if y < 0 then 1 else 0
  | j+1, y => exp (-price (q^2) j * y^2)

def residue (q D : ℝ) (n : ℕ) := 4*(q*D/(1-q^2))^3/(3*√n)

variable {q : ℝ} {n : ℕ}

lemma pos (a : 0 < q) (b : q < 1) (j : ℕ) : 0 < price (q^2) j := by
  have : 0 < 1 - (q^2)^(j+1) :=
    sub_pos.mpr (AgeFlips.less (by positivity) (by nlinarith) j)
  unfold price AgeSeries.term
  positivity

lemma compare (a : 0 < q) (b : q < 1) (hn : 0 < n) (x : Word n)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (f : ℝ → ℝ) (h : ∀ y, f y ≤ exp (-t*y+d)) :
    mean q x f ≤ exp (cost q (excess x) t n + d) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment a b hn x ht) (exp_pos d).le)
  unfold mean
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  rw [mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => bit_pos a b _ _)

theorem tilt (a : 0 < q) (b : q < 1) (hn : 0 < n) (x : Word n)
    {D : ℝ} (hd : 0 ≤ D) (hx : 0 ≤ excess x) (j : ℕ) :
    mean q x (test q j) ≤
      exp (-price (q^2) j * (min (excess x) D)^2 + residue q D n) := by
  let Z := min (excess x) D
  have z : 0 ≤ Z := le_min hx hd
  have ez : Z ≤ excess x := min_le_left _ _
  have dz : Z ≤ D := min_le_right _ _
  have h : 0 < 1-q^2 := by nlinarith
  have rem (t : ℝ) (ht : 0 ≤ t) (le : t*(1-q^2) ≤ q*Z) :
      4*t^3/(3*√n) ≤ residue q D n := by
    have bound : t ≤ q*D/(1-q^2) :=
      (le_div_iff₀ h).mpr (le.trans (mul_le_mul_of_nonneg_left dz a.le))
    unfold residue
    gcongr
  cases j with
  | zero =>
    let t := q*Z/(1-q^2)
    have ht : 0 ≤ t := by unfold t; positivity
    have r := rem t ht (le_of_eq (div_mul_cancel₀ _ h.ne'))
    refine le_trans (compare a b hn x ht 0 (test q 0) ?_) ?_
    · intro y
      simp only [test,add_zero]
      split
      · exact one_le_exp_iff.mpr (by nlinarith)
      exact (exp_pos _).le
    rw [add_zero, exp_le_exp, cost]
    have v : -t*q*Z + (1-q^2)*t^2/2 = -price (q^2) 0 * Z^2 := by
      unfold price AgeSeries.term t
      norm_num
      field_simp
      ring
    change _ ≤ -price (q^2) 0 * Z^2 + _
    linarith [mul_le_mul_of_nonneg_left ez (mul_nonneg ht a.le)]
  | succ j =>
    let A := price (q^2) j
    have p : 0 < A := pos a b j
    let t := 2*A*q*Z/(1+2*A*(1-q^2))
    have ht : 0 ≤ t := by unfold t; positivity
    have r := rem t ht (by
      unfold t
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_nonneg a.le z])
    refine le_trans (compare a b hn x ht (t^2/(4*A)) (test q (j+1)) (fun y => tangent y t A p)) ?_
    rw [exp_le_exp, cost]
    have v := exponent A q Z (excess x) p a b z ez
    change -t*q*excess x + _ + _ ≤ -(price (q^2) j*q^2/(1+2*price (q^2) j*(1-q^2)))*Z^2 at v
    rw [CollectiveRate.next (by positivity) (by nlinarith)] at v
    change _ ≤ -price (q^2) (j+1) * Z^2 + _
    linarith

end CollectiveTilt
#print axioms CollectiveTilt.tilt
