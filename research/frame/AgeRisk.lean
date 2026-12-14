import Ages
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/- Give each written row its own two independent noise masks. The
   old row retains the first mask when the second mask arrives.
   Only within one election are the two rows independent. -/
noncomputable section
open Finset Real
namespace AgeRisk
variable {I X : Type} [Fintype I] [Fintype X]

theorem pair [DecidableEq I] {p : X → ℝ} (total : ∑ x, p x = 1)
    (i j : I) (ne : i ≠ j) (f g : X → ℝ) :
    ∑ w : I → X, (∏ t, p (w t)) * (f (w i) * g (w j)) =
      (∑ x, p x * f x) * (∑ x, p x * g x) := by
  let h (t : I) (x : X) := p x *
    ((if i = t then f x else 1) * (if j = t then g x else 1))
  calc
    _ = ∑ w : I → X, ∏ t, h t (w t) := by
      apply sum_congr rfl
      intro w _
      simp only [h, prod_mul_distrib]; simp
    _ = ∏ t, ∑ x, h t x := (Fintype.prod_sum (κ := fun _ : I => X) h).symm
    _ = ∏ t : I, ((if i = t then ∑ x, p x*f x else 1) *
          (if j = t then ∑ x, p x*g x else 1)) := by
      apply prod_congr rfl
      intro t _
      by_cases a : i = t
      · subst t; simp [h,ne.symm]
      · by_cases b : j = t
        · subst t; simp [h,ne]
        · simp [h,a,b,total]
    _ = _ := by simp only [prod_mul_distrib]; simp

def prob (q : ℝ) (e : Bool) := if e then (1-q)/2 else (1+q)/2
def root (q : ℝ) := √(1-q^2)
def ratio (q : ℝ) (e : Bool) := root q / (2 * prob q e)
def mask (q : ℝ) (a : Bool × Bool) := prob q a.1 * prob q a.2

variable {q : ℝ} {r : ℕ}

theorem prob_pos (lo : 0 < q) (hi : q < 1) (b : Bool) : 0 < prob q b := by
  cases b <;> simp [prob] <;> linarith

theorem ratio_pos (lo : 0 < q) (hi : q < 1) (b : Bool) : 0 < ratio q b := by
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) (mul_pos (by norm_num) (prob_pos lo hi b))

theorem cancel (lo : 0 < q) (hi : q < 1) (b : Bool) :
    ratio q b * ratio q (!b) = 1 := by
  rw [ratio,ratio,div_mul_div_comm,root,Real.mul_self_sqrt (by nlinarith)]
  exact (div_eq_one_iff_eq (by have := prob_pos lo hi b; have := prob_pos lo hi (!b)
                               positivity)).mpr (by cases b <;> simp [prob] <;> ring)

theorem mean (lo : 0 < q) (hi : q < 1) :
    ∑ b, prob q b * ratio q b = root q := by
  have a := prob_pos lo hi true
  have b := prob_pos lo hi false
  rw [Fintype.sum_bool,ratio,ratio]
  field_simp
  ring

theorem mask_total (q : ℝ) : ∑ a, mask q a = 1 := by
  simp [Fintype.sum_prod_type,mask,prob]
  ring

theorem one (lo : 0 < q) (hi : q < 1) :
    ∑ a, mask q a * ratio q a.1 = root q := by
  rw [← mean lo hi]
  simp [Fintype.sum_prod_type,mask,prob]
  ring

theorem two (lo : 0 < q) (hi : q < 1) :
    ∑ a, mask q a * ratio (q^2) (xor a.1 a.2) = root (q^2) := by
  rw [← mean (by positivity : 0 < q^2) (by nlinarith)]
  simp [Fintype.sum_prod_type,mask,prob]
  ring

#print axioms pair
#print axioms cancel
#print axioms mean
#print axioms mask_total
#print axioms one
#print axioms two

abbrev Draw (r : ℕ) := Fin r → Bool × Bool
abbrev Word (r : ℕ) := Fin r → Bool
def row (q : ℝ) (a : Draw r) := ∏ i, mask q (a i)
def fresh (a : Draw r) (b : Bool) : Word r := fun i => xor b (a i).1
def older (a : Draw r) (x : Word r) : Word r := fun i => xor (x i) (a i).2

def price (q : ℝ) (x : Word r) (b : Bool) := ∏ i, ratio q (xor b (x i))

theorem mass (q : ℝ) (r : ℕ) : ∑ a : Draw r, row q a = 1 := by
  let f (_ : Fin r) := mask q
  unfold row
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool × Bool) f]
  simp [f,mask_total]

theorem positive (lo : 0 < q) (hi : q < 1) (x : Word r) (b : Bool) :
    0 < price q x b := prod_pos fun _ _ => ratio_pos lo hi _

theorem inverse (lo : 0 < q) (hi : q < 1) (x : Word r) :
    price q x false * price q x true = 1 := by
  unfold price
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  simpa using cancel lo hi (x i)

theorem new_mean (lo : 0 < q) (hi : q < 1) (r : ℕ) (b : Bool) :
    ∑ a : Draw r, row q a * price q (fresh a b) b = (root q)^r := by
  let f (_ : Fin r) (m : Bool × Bool) := mask q m * ratio q m.1
  have e := Fintype.prod_sum (κ := fun _ : Fin r => Bool × Bool) f
  simp only [f,one lo hi,prod_const,card_univ,Fintype.card_fin] at e
  rw [e]
  apply sum_congr rfl
  intro a _
  simp [row,price,fresh,prod_mul_distrib]

theorem old_mean (lo : 0 < q) (hi : q < 1) (r : ℕ) (b : Bool) :
    ∑ a : Draw r, row q a * price (q^2) (older a (fresh a b)) b = (root (q^2))^r := by
  let f (_ : Fin r) (m : Bool × Bool) := mask q m * ratio (q^2) (xor m.1 m.2)
  have e := Fintype.prod_sum (κ := fun _ : Fin r => Bool × Bool) f
  simp only [f,two lo hi,prod_const,card_univ,Fintype.card_fin] at e
  rw [e]
  apply sum_congr rfl
  intro a _
  simp [row,price,fresh,older,prod_mul_distrib]

#print axioms mass
#print axioms inverse
#print axioms new_mean
#print axioms old_mean
end AgeRisk
