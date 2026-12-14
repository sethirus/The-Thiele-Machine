import Arc

/- Symmetric secants in place of differentiating the matrix log.
   Only the real upper bound depends on t in the final inequality. -/
noncomputable section
open scoped ComplexOrder
open HermitianMat Bend Arc
namespace Secant
variable {A : Type*} [Fintype A] [DecidableEq A] {M V : H A}

def L (M V : H A) (t : ℝ) :=
  (2*t)⁻¹ • ((M+t • V).log - (M-t • V).log)

def debt (M V : H A) (t z : ℝ) :=
  M.log + z • L M V t - (M+z • V).log

theorem half {t : ℝ} (ht : 0 < t) :
    t • L M V t = (2:ℝ)⁻¹ • ((M+t • V).log - (M-t • V).log) := by
  rw [L,smul_smul,show t*(2*t)⁻¹ = (2:ℝ)⁻¹ by field_simp]

theorem low (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t z : ℝ} (ht : 0 < t) (hz : t ≤ z) (hi : z ≤ 1) :
    0 ≤ debt M V t z := by
  have h := ht.trans_le hz
  obtain ⟨pt,qt,_⟩ := even p q ht.le (hz.trans hi)
  have a := log_concave pt qt (a := (2:ℝ)⁻¹) (b := (2:ℝ)⁻¹) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (2:ℝ)⁻¹ • (M+t • V) + (2:ℝ)⁻¹ • (M-t • V) = M by module] at a
  have b := log_concave (mid p q) (even p q h.le hi).1
    (a := 1-t/z) (b := t/z) (sub_nonneg.mpr ((div_le_one h).mpr hz))
    (div_nonneg ht.le h.le) (by ring)
  rw [show (1-t/z) • M + (t/z) • (M+z • V) = M+t • V by
    rw [smul_add,smul_smul,div_mul_cancel₀ _ h.ne']; module] at b
  have c : 0 ≤ (t/z) • debt M V t z := by
    rw [debt,smul_sub,smul_add,smul_smul,div_mul_cancel₀ _ h.ne',half ht]
    exact (add_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)).trans_eq (by module)
  simpa only [inv_smul_smul₀ (div_pos ht h).ne'] using
    smul_nonneg (inv_nonneg.mpr (div_pos ht h).le) c

theorem lower (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (hi : t < 1) :
    Real.log (1-t) • (1 : H A) + M.log ≤ (M+t • V).log := by
  have m := mid p q
  letI : NonSingular M := nonSingular_of_posDef m
  have a : ((1-t) • M).mat.PosDef := by rw [mat_smul]; exact m.smul (sub_pos.mpr hi)
  rw [← log_smul (sub_pos.mpr hi).ne']
  apply log_mono a
  apply sub_nonneg.mp
  rw [show M+t • V - (1-t) • M = t • (M+V) by module]
  exact smul_nonneg ht (show 0 ≤ M+V from zero_le_iff.mpr p.posSemidef)

theorem upper (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (hi : t < 1) :
    (M+t • V).log ≤ Real.log (1+t) • (1 : H A) + M.log := by
  letI : NonSingular M := nonSingular_of_posDef (mid p q)
  rw [← log_smul (show 1+t ≠ 0 by linarith)]
  apply log_mono (even p q ht hi.le).1
  apply sub_nonneg.mp
  rw [show (1+t) • M - (M+t • V) = t • (M-V) by module]
  exact smul_nonneg ht (show 0 ≤ M-V from zero_le_iff.mpr q.posSemidef)

theorem slope (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t : ℝ} (ht : 0 < t) (hi : t < 1) :
    L M V t ≤ (1-t)⁻¹ • (1 : H A) := by
  have a := lower (M := M) (V := -V) (by simpa only [← sub_eq_add_neg])
    (by simpa only [sub_neg_eq_add]) ht.le hi
  rw [smul_neg,← sub_eq_add_neg] at a
  have b := sub_le_sub (upper p q ht.le hi) a
  rw [add_sub_add_right_eq_sub,← sub_smul] at b
  have h := smul_le_smul_of_nonneg_left b (inv_nonneg.mpr (by positivity : 0 ≤ 2*t))
  rw [smul_smul] at h
  refine h.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2*t)]
  have r := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+t)
  have u := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hi))
  rw [Real.log_inv] at u
  have i := mul_inv_cancel₀ (sub_pos.mpr hi).ne'
  have j : 1 ≤ (1-t)⁻¹ := (one_le_inv₀ (sub_pos.mpr hi)).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left j ht.le]

theorem cap (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {t z : ℝ} (ht : 0 < t) (hz : t ≤ z) (hi : z < 1) :
    debt M V t z ≤ (z*(1-t)⁻¹ - Real.log (1-z)) • (1 : H A) := by
  have a := smul_le_smul_of_nonneg_left (slope p q ht (hz.trans_lt hi)) (ht.le.trans hz)
  rw [smul_smul] at a
  exact (sub_le_sub (add_le_add_right a M.log) (lower p q (ht.le.trans hz) hi)).trans_eq (by module)
#print axioms low
#print axioms cap
end Secant
