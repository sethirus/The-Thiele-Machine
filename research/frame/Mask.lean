import Vote

/- A classical memory holds a word. A mask exchanges exactly the selected
   digits. The experimenter can use the resulting word but cannot read
   the fresh independent mask. -/
noncomputable section
open Finset Majority
namespace Mask
variable {n : ℕ}

def swap (m s : Word n) : Word n := univ.filter fun i => ¬(i ∈ m ↔ i ∈ s)

theorem twice (m s : Word n) : swap m (swap m s) = s := by
  ext i
  by_cases a : i ∈ m <;> simp [swap,a]

theorem commute (m s : Word n) : swap m s = swap s m := by
  ext i
  simp [swap, iff_comm]

def change (m : Word n) : Equiv.Perm (Word n) :=
  ⟨swap m,swap m,twice m,twice m⟩

theorem shift (m : Word n) (f : Word n → ℝ) :
    ∑ s, f (swap m s) = ∑ s, f s := Equiv.sum_comp (change m) f

theorem all (n : ℕ) : (univ : Word n).powerset = univ := by ext; simp

theorem total (n : ℕ) (p : ℝ) : ∑ s : Word n, weight p s = 1 := by
  simpa only [all] using Majority.mass p n

def noisy (p : Prob) (q : ProbDistribution (Word n)) : ProbDistribution (Word n) :=
  ProbDistribution.mk' (fun s => ∑ m : Word n, weight p m * q (swap m s))
    (by
      intro i
      apply sum_nonneg
      intro m _
      exact mul_nonneg (mul_nonneg (pow_nonneg p.2.1 _)
        (pow_nonneg (sub_nonneg.mpr p.2.2) _)) (q _).2.1)
    (by
      have h : ∑ s, (q s : ℝ) = 1 := q.2
      rw [sum_comm]
      simp_rw [← mul_sum,shift _ (fun s => (q s : ℝ)), h,mul_one]
      exact total n p)

theorem entry (p : Prob) (q : ProbDistribution (Word n)) (s : Word n) :
    (noisy p q s : ℝ) = ∑ m : Word n, weight p m * q (swap m s) := rfl

def fair : Prob := ⟨1/2,by constructor <;> norm_num⟩

theorem blank (q : ProbDistribution (Word n)) (s : Word n) :
    (noisy fair q s : ℝ) = 1/2^n := by
  have a (m : Word n) : weight fair m = 1/2^n := by
    have le := card_le_univ m
    rw [Fintype.card_fin] at le
    change (1/2:ℝ)^m.card*(1-1/2)^(n-m.card) = _
    rw [show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le le,div_pow,one_pow]
  have h : ∑ i, (q i : ℝ) = 1 := q.2
  rw [entry]
  simp_rw [a,commute _ s]
  rw [← mul_sum,shift _ (fun i => (q i : ℝ)),h,mul_one]

theorem toggle (m s : Word n) (x : Vote.Wire n) :
    Vote.phase m x * Vote.column s x = Vote.column (swap m s) x := by
  unfold Vote.phase Vote.column
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  by_cases a : i ∈ m <;> by_cases b : i ∈ s <;> cases e : x i <;>
    simp [Vote.sign,swap,a,b,div_eq_mul_inv]
#print axioms entry
#print axioms blank
#print axioms toggle
end Mask
