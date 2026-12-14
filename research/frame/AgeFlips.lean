import AgeRate

/- Every row has its own list of independent masks. Later reads of the
   same digit must use the same prefix of this list. -/
noncomputable section
open Finset AgeRisk
namespace AgeFlips

variable {I X J : Type} [Fintype I] [Fintype X] [Fintype J]
theorem independent [DecidableEq I] (p : I → X → ℝ) (f : I → X → ℝ) :
    ∑ w : I → X, (∏ i, p i (w i)) * ∏ i, f i (w i) =
      ∏ i, ∑ x, p i x * f i x := by
  rw [Fintype.prod_sum (κ := fun _ : I => X) (fun i x => p i x * f i x)]
  simp only [prod_mul_distrib]

theorem separate [DecidableEq I] (p : X → ℝ) (total : ∑ x, p x = 1)
    (j : J → I) (inj : Function.Injective j) (f : J → X → ℝ) :
    ∑ w : I → X, (∏ i, p (w i)) * ∏ k, f k (w (j k)) =
      ∏ k, ∑ x, p x * f k x := by
  let g (i : I) (x : X) := ∏ k, if j k = i then f k x else 1
  have e (w : I → X) : ∏ k, f k (w (j k)) = ∏ i, g i (w i) := by
    unfold g
    rw [prod_comm]
    simp
  simp_rw [e]
  rw [independent (fun _ => p) g]
  have at_i (i : I) : ∑ x, p x * g i x =
      ∏ k, if j k = i then ∑ x, p x * f k x else 1 := by
    classical
    by_cases hit : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := hit
      simp [g,inj.eq_iff]
    · push Not at hit
      simp [g,hit,total]
  simp_rw [at_i]
  rw [prod_comm]
  simp

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

variable {q : ℝ} {r d : ℕ}
def atBit (w : Word d) (i : ℕ) := if h : i < d then w ⟨i,h⟩ else false

def parity (w : Word d) : ℕ → Bool
  | 0 => false
  | i+1 => xor (parity w i) (atBit w i)

theorem parity_sign (w : Word d) (n : ℕ) :
    sign (parity w n) = ∏ i : Fin d, if i.val < n then sign (w i) else 1 := by
  induction n with
  | zero => simp [parity, sign]
  | succ n ih =>
    rw [parity,sign_xor,ih]
    by_cases h : n < d
    · rw [show sign (atBit w n) =
          ∏ i : Fin d, if (⟨n,h⟩ : Fin d) = i then sign (w i) else 1 by simp [atBit,h]]
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases e : n = i.val
      · simp [e]
      · by_cases b : i.val < n
        · simp [Fin.ext_iff,e,b,show i.val < n+1 by omega]
        · simp [Fin.ext_iff,e,b,show ¬ i.val < n+1 by omega]
    · simp [atBit,h,sign,show ∀ i : Fin d, i.val < n from fun i => by omega,
        show ∀ i : Fin d, i.val < n+1 from fun i => by omega]

def digit (q : ℝ) (w : Word d) := ∏ i, prob q (w i)

theorem digit_mass (q : ℝ) (d : ℕ) : ∑ w : Word d, digit q w = 1 := by
  unfold digit
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool) (fun _ => prob q)]
  have z : ∑ b, prob q b = 1 := by rw [Fintype.sum_bool]; simp [prob]; ring
  simp only [z, prod_const_one]

theorem retain (q : ℝ) (n : ℕ) (enough : n ≤ d) :
    ∑ w : Word d, digit q w * sign (parity w n) = q^n := by
  simp_rw [parity_sign]
  unfold digit
  rw [independent (fun _ : Fin d => prob q)
    (fun i b => if i.val < n then sign b else 1)]
  have h (i : Fin d) : (∑ b, prob q b * (if i.val < n then sign b else 1)) =
      if i.val < n then q else 1 := by
    rw [Fintype.sum_bool]
    by_cases e : i.val < n <;> simp [e,prob,sign] <;> ring
  simp_rw [h]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < n then q else 1),prod_ite]
  have eq : (range d).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [eq]
  simp

theorem digit_mean (q : ℝ) (n : ℕ) (enough : n ≤ d) (f : Bool → ℝ) :
    ∑ w : Word d, digit q w * f (parity w n) =
      ∑ b, prob (q^n) b * f b := by
  let a := (f false + f true)/2
  let b := (f false - f true)/2
  have h (c : Bool) : f c = a + sign c*b := by
    cases c <;> simp [a,b,sign] <;> ring
  calc
    _ = ∑ w : Word d, (digit q w*a + digit q w * sign (parity w n)*b) := by
      apply sum_congr rfl
      intro w _
      rw [h (parity w n)]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, digit_mass, retain q n enough,Fintype.sum_bool]
      simp [a,b,prob]
      ring

abbrev Life (r d : ℕ) := Fin r → Word d
def weight (q : ℝ) (w : Life r d) := ∏ i, digit q (w i)
def aged (w : Life r d) (n : ℕ) (b : Bool) : Word r :=
  fun i => xor b (parity (w i) n)

theorem life_mass (q : ℝ) (r d : ℕ) : ∑ w : Life r d, weight q w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Word d) (fun _ => digit q)]
  simp [digit_mass]

theorem less (lo : 0 < q) (hi : q < 1) (n : ℕ) : q^(n+1) < 1 :=
  pow_lt_one₀ lo.le hi (by omega)

theorem cost (lo : 0 < q) (hi : q < 1) (n : ℕ) (hn : n < d) (r : ℕ) (b : Bool) :
    ∑ w : Life r d, weight q w * price (q^(n+1)) (aged w (n+1) b) b =
      (root (q^(n+1)))^r := by
  unfold weight price aged
  have eq (c : Bool) : xor b (xor b c) = c := by cases b <;> cases c <;> rfl
  simp only [eq]
  rw [independent (fun _ : Fin r => digit q)
    (fun _ w => ratio (q^(n+1)) (parity w (n+1)))]
  simp only [digit_mean q (n+1) hn, mean (by positivity : 0 < q^(n+1)) (less lo hi n),
    prod_const,card_univ,Fintype.card_fin]

#print axioms separate
#print axioms digit_mean
#print axioms life_mass
#print axioms cost
end AgeFlips
