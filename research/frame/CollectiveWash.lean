import CollectiveSign
import CollectiveRate

/- Read true as a vote for the pole that led just before this wash.
   Every possible output string is counted, even one that reverses the lead. -/
noncomputable section
open Real Finset CollectiveRate
namespace CollectiveWash

abbrev Word (n : ℕ) := Fin n → Bool
def vote (b : Bool) : ℝ := if b then 1 else -1
def bit (q : ℝ) (x y : Bool) := (1 + q * vote x * vote y) / 2

variable {n : ℕ} {q : ℝ}

def law (q : ℝ) (x y : Word n) := ∏ i, bit q (x i) (y i)
def excess (x : Word n) := (∑ i, vote (x i)) / √n
def mean (q : ℝ) (x : Word n) (f : ℝ → ℝ) := ∑ y, law q x y * f (excess y)
def cost (q z t : ℝ) (n : ℕ) := -t*q*z + (1-q^2)*t^2/2 + 4*t^3/(3*√n)

lemma bit_pos (a : 0 < q) (b : q < 1) (x y : Bool) : 0 ≤ bit q x y := by
  cases x <;> cases y <;> simp [bit,vote] <;> linarith

theorem unit (q : ℝ) (x : Word n) : ∑ y, law q x y = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i => bit q (x i))]
  apply prod_eq_one
  intro i _
  simp [bit,vote]
  ring

lemma single (a : 0 < q) (b : q < 1) (x : Bool) {u : ℝ} (hu : 0 ≤ u) :
    ∑ y, bit q x y * exp (-u * vote y) ≤
      exp (-q * vote x * u + (1-q^2)*u^2/2 + 4*u^3/3) := by
  have h := CollectiveSign.sign (r := -q * vote x)
    (by cases x <;> simp [vote] <;> linarith) (by cases x <;> simp [vote] <;> linarith) hu
  cases x <;> simp [bit,vote,CollectiveSign.mass,CollectiveSign.up,CollectiveSign.down] at h ⊢ <;>
    convert h using 1 <;> ring

theorem moment (a : 0 < q) (b : q < 1) (hn : 0 < n) (x : Word n)
    {t : ℝ} (ht : 0 ≤ t) :
    mean q x (fun z => exp (-t*z)) ≤ exp (cost q (excess x) t n) := by
  let u := t / √n
  let f (i : Fin n) (y : Bool) := bit q (x i) y * exp (-u * vote y)
  let g (i : Fin n) := -q * vote (x i) * u + (1-q^2)*u^2/2 + 4*u^3/3
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ = ∑ y : Word n, ∏ i, f i (y i) := by
      apply sum_congr rfl
      intro y _
      unfold law excess f
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
      unfold u
      ring_nf
    _ = ∏ i, ∑ y, f i y := (Fintype.prod_sum (κ := fun _ : Fin n => Bool) f).symm
    _ ≤ ∏ i, exp (g i) := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun y _ => mul_nonneg (bit_pos a b _ _) (exp_pos _).le
      exact fun i _ => single a b (x i) hu
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [g,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      unfold cost excess u
      have s : 0 < √(n:ℝ) := by positivity
      have e := sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
      field_simp
      ring_nf
      simp only [e, show √(n:ℝ)^3 = √(n:ℝ)*n by rw [pow_succ, e]; ring]
      ring

end CollectiveWash
#print axioms CollectiveWash.unit
#print axioms CollectiveWash.moment
