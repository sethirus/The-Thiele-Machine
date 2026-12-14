import Vote

/- A full orthonormal basis for the sealed box. Each column has one
   classical reserve word. The active sign word is indexed instead
   by the majority bit and the note that makes the vote reversible. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open Majority Vote Finset SealedMemory
namespace Bank
abbrev Bit := Fin 1 → Bool
abbrev Slot (l m : ℕ) := Note l × Wire m

def bit : Bit ≃ Bool where
  toFun a := a 0
  invFun b _ := b
  left_inv a := by funext i; exact congrArg a (Subsingleton.elim _ _)
  right_inv _ := rfl

variable {l m : ℕ}
def splitAt (l m : ℕ) : Wire (l+m) ≃ Wire l × Wire m where
  toFun x := (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd l i))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by ext <;> simp [Fin.append_left, Fin.append_right]

def names (odd : Odd l) (m : ℕ) : Bit × Slot l m ≃ Word l × Wire m :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr ((Equiv.prodCongr bit (Equiv.refl _)).trans
      (Majority.pairing odd).symm) (Equiv.refl _))

def dimension (odd : Odd l) (m : ℕ) : Bit × Slot l m ≃ Wire (l+m) :=
  (names odd m).trans ((Equiv.prodCongr
    (Fintype.equivOfCardEq (by simp [Word, Wire])) (Equiv.refl _)).trans (splitAt l m).symm)

def line (j : Word l × Wire m) (x : Wire (l+m)) : ℂ :=
  if (splitAt l m x).2 = j.2 then ↑(column j.1 (splitAt l m x).1) else 0

theorem inner (i j : Word l × Wire m) :
    ∑ x, star (line i x) * line j x = if i = j then 1 else 0 := by
  rw [← (splitAt l m).symm.sum_comp]
  simp only [line, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  by_cases h : i.2 = j.2
  · have e := congrArg Complex.ofReal (orthogonal i.1 j.1)
    simp [apply_ite Complex.ofReal] at e
    simpa [h, Prod.ext_iff, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)] using e
  · have h' : j.2 ≠ i.2 := Ne.symm h
    simp [Prod.ext_iff, h, h', apply_ite (star : ℂ → ℂ), ite_mul, mul_ite]

def frame (odd : Odd l) (m : ℕ) : Matrix (Wire (l+m)) (Bit × Slot l m) ℂ :=
  Matrix.of fun x j => line (names odd m j) x

theorem gram (odd : Odd l) (m : ℕ) :
    (frame odd m)ᴴ * frame odd m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frame, Matrix.of_apply, inner,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]

theorem full (odd : Odd l) (m : ℕ) :
    frame odd m * (frame odd m)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (dimension odd m)).mp (gram odd m)

section
variable {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def iso (V : Matrix B A ℂ) (h : Vᴴ * V = 1) : CPTPMap A B where
  toLinearMap := MatrixMap.conj V
  cp := MatrixMap.conj_isCompletelyPositive V
  TP := by intro; simp [Matrix.trace_mul_cycle V, h]

def pick (e : A → B) : Matrix B A ℂ :=
  Matrix.of fun b a => if b = e a then 1 else 0

omit [Fintype A] [DecidableEq A] in
theorem select (X : Matrix C B ℂ) (e : A → B) (i : C) (j : A) :
    (X * pick e) i j = X i (e j) := by
  simp [pick, Matrix.mul_apply, mul_ite]

omit [Fintype A] in
theorem picked {e : A → B} (h : Function.Injective e) : (pick e)ᴴ * pick e = 1 := by
  ext i j
  rw [select]
  simp [Matrix.one_apply, pick, h.eq_iff, eq_comm]

omit [Fintype A] in
theorem compose [Fintype C] [DecidableEq C] (Y : Matrix C B ℂ) (X : Matrix B A ℂ)
    (y : Yᴴ * Y = 1) (x : Xᴴ * X = 1) : (Y * X)ᴴ * (Y * X) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, y, Matrix.one_mul, x]

end

def idx (odd : Odd l) (d : Wire m) (s : Word l) (a : Bit) : Bit × Slot l m :=
  (bit.symm (decide (bit a ≠ (vote odd s).1)), (vote odd s).2, d)

theorem inj (odd : Odd l) (d : Wire m) (s : Word l) : Function.Injective (idx odd d s) := by
  intro a b h
  apply bit.injective
  cases e : (vote odd s).1 <;> simpa [idx, e] using h

def code (odd : Odd l) (d : Wire m) (s : Word l) :=
  frame odd m * pick (idx odd d s)

theorem fits (odd : Odd l) (d : Wire m) (s : Word l) : (code odd d s)ᴴ * code odd d s = 1 :=
  compose _ _ (gram odd m) (picked (inj odd d s))

theorem word (odd : Odd l) (d : Wire m) (s : Word l) (a : Bit) :
    names odd m (idx odd d s a) = (if bit a then sᶜ else s, d) := by
  have h : (Majority.pairing odd).symm (vote odd s) = s := (Majority.pairing odd).left_inv s
  have h' : (Majority.pairing odd).symm (vote odd sᶜ) = sᶜ := (Majority.pairing odd).left_inv sᶜ
  rw [paired] at h'
  change ((Majority.pairing odd).symm
    (bit (bit.symm (decide (bit a ≠ (vote odd s).1))), (vote odd s).2), d) = _
  rw [Equiv.apply_symm_apply]
  cases e : bit a <;> simp [h, h']

theorem entry (odd : Odd l) (d : Wire m) (s : Word l) (x : Wire (l+m)) (a : Bit) :
    code odd d s x a =
      if (splitAt l m x).2 = d then
        (phase s (splitAt l m x).1 : ℂ) * column (if bit a then univ else ∅) (splitAt l m x).1
      else 0 := by
  rw [code, select, frame, Matrix.of_apply, word, line]
  simp [← Complex.ofReal_mul, exchange]

#print axioms inner
#print axioms gram
#print axioms full
#print axioms picked
#print axioms fits
#print axioms word
#print axioms entry
end Bank
