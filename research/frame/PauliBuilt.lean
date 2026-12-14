import TwoCopies
import WireBase
import Mathlib.Tactic.Module

/- Compute the three nonzero differences in the four-conjugation
   average. A scalar phase on the signed swap cancels in conjugation. -/
noncomputable section
open Matrix TwoCopies BlockEnergy CornerGain SliceGain
open scoped MatrixOrder ComplexOrder
namespace PauliBuilt
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ
local notation "Small" => Matrix Bool Bool ℂ

def three (P Q R : Mat) (X : Mat) :=
  (4⁻¹ : ℝ) • ((X - P*X*Pᴴ) + (X - Q*X*Qᴴ) + (X - R*X*Rᴴ))

omit [DecidableEq n] in
lemma price (P Q R : Mat) : Built (three P Q R) :=
  Built.weight _ (by norm_num) (.add (.add (.change P) (.change Q)) (.change R))

omit [DecidableEq n] in
lemma phase (W X : Mat) :
    (Complex.I • W) * X * (Complex.I • W)ᴴ = W * X * Wᴴ := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp

lemma single_eq : bit = three (tile 0 0 1 1) (tile 0 0 (-1) 1) (tile 1 (-1) 0 0) := by
  let P := tile 0 0 1 1
  let Q := tile 0 0 (-1) 1
  let R := tile 1 (-1) 0 0
  change bit = three P Q R
  funext X
  ext i j
  cases i <;> cases j <;>
    simp [bit, three, Matrix.mul_apply, P, Q, R, tile, Complex.real_smul] <;> ring

theorem single : Built bit := by
  rw [single_eq]
  exact price _ _ _

omit [DecidableEq n] in
lemma inherited {L : Mat → Mat} (h : Built L) : Built (old L) := by
  induction h with
  | change W =>
    have e : old (fun X => X - W * X * Wᴴ) =
        fun X => X - both W W * X * (both W W)ᴴ := by
      funext X
      rw [← fromBlocks_toBlocks X]
      simp [old, both, fromBlocks_conjTranspose, fromBlocks_multiply, sub_eq_add_neg,
        fromBlocks_add, fromBlocks_neg]
    rw [e]
    exact .change _
  | @add L M l r i j =>
    have e : old (fun X => L X + M X) = fun X => old L X + old M X := by
      funext X
      simp [old, fromBlocks_add]
    rw [e]
    exact .add i j
  | @weight L r hr l i =>
    have e : old (fun X => r • L X) = fun X => r • old L X := by
      funext X
      simp [old, fromBlocks_smul]
    rw [e]
    exact .weight r hr i

def fresh (X : Big) :=
  let M := (2⁻¹ : ℝ) • (X.toBlocks₁₁ + X.toBlocks₂₂)
  X - both M M

lemma appended_eq : (fresh : Big → Big) =
    three (fromBlocks 0 1 1 0) (fromBlocks 0 (-1) 1 0) (both 1 (-1)) := by
  let P : Big := fromBlocks 0 1 1 0
  let Q : Big := fromBlocks 0 (-1) 1 0
  let R : Big := both 1 (-1)
  change fresh = three P Q R
  funext X
  rw [← fromBlocks_toBlocks X]
  simp [fresh, three, P, Q, R, both, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg,
    fromBlocks_smul, fromBlocks_conjTranspose, fromBlocks_multiply]
  repeat' constructor
  all_goals module

theorem appended : Built (fresh : Big → Big) := by
  rw [appended_eq]
  exact price _ _ _

theorem extend {L : Mat → Mat} (h : Built L) : Built (lift L) :=
  Built.add (inherited h) appended

omit [DecidableEq n] in
lemma adjoint {L : Mat → Mat} (h : Built L) (X : Mat) : L Xᴴ = (L X)ᴴ := by
  induction h with
  | change W => simp [Matrix.mul_assoc]
  | add l r i j => simp [i,j]
  | weight r hr l i => simp [i]

end PauliBuilt
#print axioms PauliBuilt.phase
#print axioms PauliBuilt.single
#print axioms PauliBuilt.inherited
#print axioms PauliBuilt.appended
#print axioms PauliBuilt.extend
#print axioms PauliBuilt.adjoint
