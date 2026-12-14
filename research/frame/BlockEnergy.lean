import BlockEntropy

/- Appending one wire. The old generator acts on each block.
   The new contribution subtracts the projection onto equal diagonal blocks. -/
noncomputable section
open Matrix ShiftedGain ClosedGain CornerGain SliceGain BlockEntropy
namespace BlockEnergy
variable {n : Type} [Fintype n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ
local notation "Small" => Matrix Bool Bool ℂ

def E (d : ℝ) (L : Mat → Mat) (X : Mat) := pair X (L X) / d

def old (L : Mat → Mat) (X : Big) :=
  fromBlocks (L X.toBlocks₁₁) (L X.toBlocks₁₂) (L X.toBlocks₂₁) (L X.toBlocks₂₂)

def lift (L : Mat → Mat) (X : Big) :=
  let M := (2⁻¹ : ℝ) • (X.toBlocks₁₁ + X.toBlocks₂₂)
  old L X + (X - both M M)

def bit (X : Small) :=
  let m := (X false false + X true true)/2
  X - tile m m 0 0

lemma scale (r : ℝ) (X Y : Mat) : pair X (r • Y) = r * pair X Y := by
  simp [pair, Matrix.mul_smul, trace_smul, Complex.real_smul]

lemma plus (X Y Z : Mat) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp [pair, Matrix.mul_add]

lemma cauchy {d : ℝ} (hd : 0 < d) (A B : Mat) :
    pair A B ≤ d * size d A * size d B := by
  by_cases a : A = 0
  · subst A
    simp [pair, size]
  by_cases b : B = 0
  · subst B
    simp [pair, size]
  have ha : 0 < size d A := Real.sqrt_pos.mpr (div_pos (self_pos a) hd)
  have hb : 0 < size d B := Real.sqrt_pos.mpr (div_pos (self_pos b) hd)
  let X := size d B • A - size d A • B
  have h : 0 ≤ pair X X := by
    by_cases t : X = 0
    · simp [pair,t]
    exact (self_pos t).le
  unfold X at h
  rw [leftSub, rightSub, rightSub, scale, scale, scale, scale,
    swap (size d B • A) A, swap (size d B • A) B,
    swap (size d A • B) A, swap (size d A • B) B,
    scale, scale, scale, scale, swap B A, size_sq hd A, size_sq hd B] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * size d A * size d B by positivity)
  linarith only [h]

lemma blocks (A B C P Q R : Mat) :
    pair (fromBlocks A C Cᴴ B) (fromBlocks P R Rᴴ Q) =
      pair A P + pair B Q + 2 * pair C R := by
  have tr (X Y Z W : Mat) : (fromBlocks X Y Z W).trace = X.trace + W.trace := by
    simp [trace, diag_apply, Fintype.sum_sum_type, fromBlocks]
  have e := swap R C
  simp only [pair, fromBlocks_conjTranspose, conjTranspose_conjTranspose, fromBlocks_multiply,
    tr, trace_add, trace_mul_comm C Rᴴ, Complex.add_re] at e ⊢
  linarith

lemma average (A B C : Mat) :
    let M := (2⁻¹ : ℝ) • (A+B)
    pair (fromBlocks A C Cᴴ B) (both M M) =
      (pair A A + pair B B + 2*pair A B)/2 := by
  intro M
  have e := blocks A B C M M 0
  rw [conjTranspose_zero, show pair C 0 = 0 by simp [pair]] at e
  rw [both, e, scale, scale, plus, plus, swap B A]
  ring

lemma one (a b c : ℝ) : E 2 bit (tile a b c c) =
    (a^2 + b^2 + 2*c^2)/2 - ((a+b)/2)^2 := by
  rw [E, bit, rightSub, little]
  simp [pair, tile, trace, Matrix.diag, Matrix.mul_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem inequality {d : ℝ} (hd : 0 < d) (L : Mat → Mat)
    (starL : ∀ X, L Xᴴ = (L X)ᴴ) (A B C : Mat) :
    (E d L A + E d L B + 2*E d L C)/2 + E 2 bit (small d A B C) ≤
      E (2*d) (lift L) (fromBlocks A C Cᴴ B) := by
  rw [small, one]
  simp only [E, lift, old, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, starL]
  rw [plus, blocks, rightSub, mass, average, size_sq hd A, size_sq hd B, size_sq hd C]
  have h := cauchy hd A B
  field_simp
  linarith only [h]

end BlockEnergy
#print axioms BlockEnergy.cauchy
#print axioms BlockEnergy.blocks
#print axioms BlockEnergy.average
#print axioms BlockEnergy.one
#print axioms BlockEnergy.inequality
