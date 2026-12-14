import AgeRisk

/- Both histories use one fixed likelihood test. Each path carries a
   pair of flips per physical wire life. An extra unused draw keeps
   the one-vote case in the same type, with total mass one. -/
noncomputable section
open Finset Real AgeRisk
namespace AgeRead
variable {q : ℝ} {r L : ℕ}

def select (f : Bool → ℝ) := decide (f true < f false)
def first (q : ℝ) (x : Word r) := select (price q x)
def joint (q : ℝ) (x y : Word r) :=
  select fun b => price q x b * price (q^2) y b

theorem wrong (f : Bool → ℝ) (pos : ∀ b, 0 < f b) (one : f false * f true = 1)
    (b : Bool) (bad : select f ≠ b) : 1 ≤ f b := by
  have t := pos true
  have d := pos false
  cases b <;> simp [select] at bad <;> nlinarith

abbrev Roll (r L : ℕ) := Fin (L+2) → Draw r
def pick (L i : ℕ) : Fin (L+2) := ⟨i % (L+2), Nat.mod_lt _ (by omega)⟩
def law (q : ℝ) (w : Roll r L) := ∏ t, row q (w t)

theorem normalized (q : ℝ) (r L : ℕ) : ∑ w : Roll r L, law q w = 1 := by
  let f (_ : Fin (L+2)) := @row r q
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : Fin (L+2) => Draw r) f]
  simp [f,mass]

theorem nonneg (lo : 0 < q) (hi : q < 1) (w : Roll r L) : 0 ≤ law q w := by
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
    mul_nonneg (prob_pos lo hi _).le (prob_pos lo hi _).le

def get (w : Roll r L) (i : ℕ) := w (pick L i)
def read (q : ℝ) (b : Bool) (w : Roll r L) :=
  Ages.actual b (fun i => fresh (get w i)) (fun i => older (get w i))
    (first q) (joint q) (L+1)

def startCost (q : ℝ) (b : Bool) (w : Roll r L) :=
  price q (fresh (get w 0) b) b
def laterCost (q : ℝ) (b : Bool) (w : Roll r L) (i : ℕ) :=
  price q (fresh (get w (i+1)) b) b *
    price (q^2) (older (get w i) (fresh (get w i) b)) b

theorem start_mean (lo : 0 < q) (hi : q < 1) (r L : ℕ) (b : Bool) :
    ∑ w : Roll r L, law q w * startCost q b w = (root q)^r := by
  have ne : pick L 0 ≠ pick L 1 := by
    intro h
    have := congrArg Fin.val h
    simp [pick,Nat.mod_eq_of_lt (show 1 < L+2 by omega)] at this
  have p := pair (mass q r) (pick L 0) (pick L 1) ne
      (fun a => price q (fresh a b) b) (fun _ => 1)
  simpa only [mul_one,mass,new_mean lo hi] using p

theorem later_mean (lo : 0 < q) (hi : q < 1) (r L i : ℕ) (lt : i < L) (b : Bool) :
    ∑ w : Roll r L, law q w * laterCost q b w i =
      (root q * root (q^2))^r := by
  have ne : pick L (i+1) ≠ pick L i := by
    intro h
    have := congrArg Fin.val h
    simp [pick,Nat.mod_eq_of_lt (show i < L+2 by omega),
      Nat.mod_eq_of_lt (show i+1 < L+2 by omega)] at this
  have p := pair (mass q r) (pick L (i+1)) (pick L i) ne
      (fun a => price q (fresh a b) b)
      (fun a => price (q^2) (older a (fresh a b)) b)
  simpa only [old_mean lo hi,new_mean lo hi,mul_pow] using p

theorem path (lo : 0 < q) (hi : q < 1) (w : Roll r L) (b : Bool) :
    (if read q b w = b then (0:ℝ) else 1) ≤
      startCost q b w + ∑ i ∈ range L, laterCost q b w i := by
  have l : 0 < q^2 := by positivity
  have u : q^2 < 1 := by nlinarith
  have a : 0 ≤ startCost q b w := (positive lo hi _ _).le
  have c : ∀ i, 0 ≤ laterCost q b w i := fun _ =>
    (mul_pos (positive lo hi _ _) (positive l u _ _)).le
  have e : 0 ≤ ∑ i ∈ range L, laterCost q b w i := sum_nonneg fun i _ => c i
  split
  · exact add_nonneg a e
  next bad =>
    unfold read at bad
    obtain ⟨j,hj,k,err⟩ := Ages.first_error _ _ _ _ _ _ bad
    match j with
    | 0 => omega
    | 1 =>
      exact le_add_of_le_of_nonneg
        (wrong _ (positive lo hi (fresh (get w 0) b)) (inverse lo hi _) b err) e
    | i+2 =>
      have mul : ∀ (x y : Word r), 1 ≤ price q x b * price (q^2) y b ∨
          joint q x y = b := by
        intro x y
        by_cases ok : joint q x y = b
        · exact Or.inr ok
        apply Or.inl
        refine wrong (fun j => price q x j * price (q^2) y j)
          (fun j => mul_pos (positive lo hi x j) (positive l u y j)) ?_ b ok
        rw [mul_mul_mul_comm, inverse lo hi, inverse l u, one_mul]
      have d : 1 ≤ laterCost q b w i :=
        (mul (fresh (get w (i+1)) b) (older (get w i) (fresh (get w i) b))).resolve_right err
      exact le_add_of_nonneg_of_le a (d.trans
        (single_le_sum (f := laterCost q b w) (fun j _ => c j) (mem_range.mpr (by omega))))

def risk (q : ℝ) (r L : ℕ) (b : Bool) :=
  ∑ w : Roll r L, law q w * (if read q b w = b then (0:ℝ) else 1)

theorem bound (lo : 0 < q) (hi : q < 1) (r L : ℕ) (b : Bool) :
    risk q r L b ≤ root q ^ r + L * (root q * root (q^2)) ^ r := by
  unfold risk
  refine (sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (path lo hi w b)
    (nonneg lo hi w))).trans_eq ?_
  simp_rw [mul_add,mul_sum]
  rw [sum_add_distrib, start_mean lo hi, sum_comm]
  have h := sum_congr (s₁ := range L) rfl (fun i hi' =>
    later_mean lo hi r L i (mem_range.mp hi') b)
  rw [h]
  simp

def yes (q : ℝ) (r L : ℕ) (b : Bool) :=
  ∑ w : Roll r L, law q w * (if read q b w = true then (1:ℝ) else 0)

theorem separate (lo : 0 < q) (hi : q < 1) (r L : ℕ) :
    1 - 2 * (root q ^ r + L * (root q * root (q^2)) ^ r) ≤
      yes q r L true - yes q r L false := by
  have a : yes q r L true + risk q r L true = 1 := by
    unfold yes risk
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (normalized q r L)
    apply sum_congr rfl
    intro w _
    cases read q true w <;> simp
  have b : yes q r L false = risk q r L false := by
    apply sum_congr rfl
    intro w _
    cases read q false w <;> simp
  linarith [bound lo hi r L true, bound lo hi r L false]

#print axioms wrong
#print axioms normalized
#print axioms nonneg
#print axioms start_mean
#print axioms later_mean
#print axioms path
#print axioms bound
#print axioms separate
end AgeRead
