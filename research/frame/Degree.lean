import DeskRate
import Mathlib.Data.Nat.Choose.Bounds

/- Finite binomial witnesses. The formal implication is conditional on the
   displayed certificate, independent of the spectral existence argument. -/
open OutsideRoom DeskRate Finset
namespace Degree
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)
variable (b d L h : ℕ) (C : ℕ → S → ℕ)

def next (j : ℕ) (y : S) := b * (C j y + C (j+1) y)
def eval (t : ℕ) (y : S) := ∑ j ∈ range (d+1), b^t * t.choose j * C j y

structure Cert : Prop where
  base : 0 < b
  factor : 0 < L
  ends : ∀ y, C (d+1) y = 0
  top : ∃ y, 0 < C d y
  init : ∀ y, need D f k 0 y ≤ C 0 y
  found : ∀ y, C 0 y ≤ L * need D f k h y
  pay : ∀ a y j, j ≤ d → (∑ x ∈ univ.filter (fun x => f a x = y), C j x)
    ≤ next b C j y * k a
  fill : ∀ y, (∀ j ≤ d, next b C j y = C j y) ∨
    ∃ a, ∀ j ≤ d, next b C j y * k a =
      ∑ x ∈ univ.filter (fun x => f a x = y), C j x

omit [Fintype S] [DecidableEq S] in
lemma shift (t : ℕ) (y : S) (endC : C (d+1) y = 0) :
    eval b d C (t+1) y = eval b d (next b C) t y := by
  unfold eval next
  simp only [pow_succ,mul_add,sum_add_distrib]
  rw [sum_range_succ' (f := fun j => b^t * b * (t+1).choose j * C j y),
      sum_range_succ' (f := fun j => b^t * t.choose j * (b * C j y)),
      sum_range_succ (f := fun j => b^t * t.choose j * (b * C (j+1) y))]
  simp only [endC,mul_zero,add_zero,Nat.choose_zero_right,mul_one,Nat.choose_succ_succ',mul_add,
    add_mul,sum_add_distrib]
  simp only [mul_assoc,mul_comm,mul_left_comm]
  rw [add_assoc, add_comm _ (_ + _)]

omit [Fintype S] [DecidableEq S] in
lemma first (y : S) : eval b d C 0 y = C 0 y := by
  unfold eval
  rw [sum_range_succ']
  simp

omit [Fintype I] in
lemma collect (t : ℕ) (a : I) (y : S) :
    (∑ x ∈ univ.filter (fun x => f a x = y), eval b d C t x) =
      ∑ j ∈ range (d+1), b^t * t.choose j *
        ∑ x ∈ univ.filter (fun x => f a x = y), C j x := by
  simp only [eval,mul_sum]
  rw [sum_comm]

variable {D f k b d L h C}
lemma sandwich (p : Cert D f k b d L h C) (pos : ∀ a, 0 < k a) (t : ℕ) (y : S) :
    need D f k t y ≤ eval b d C t y ∧ eval b d C t y ≤ L * need D f k (t+h) y := by
  induction t generalizing y with
  | zero => rw [first,zero_add]; exact ⟨p.init y,p.found y⟩
  | succ t ih =>
    rw [shift _ _ _ _ _ (p.ends y), Nat.succ_add]
    constructor
    · rw [need]
      refine max_le ((ih y).1.trans ?_) (Finset.sup_le_iff.mpr fun a _ => (divide (pos a)).mpr ?_)
      · apply sum_le_sum
        intro j _
        exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ p.base))
      · refine (sum_le_sum fun x _ => (ih x).1).trans ?_
        rw [collect,eval,sum_mul]
        apply sum_le_sum
        intro j hj
        rw [mul_assoc _ (next b C j y) (k a)]
        exact Nat.mul_le_mul_left _ (p.pay a y j (Nat.le_of_lt_succ (mem_range.mp hj)))
    · rcases p.fill y with keep|⟨a,hit⟩
      · refine le_trans ?_ ((ih y).2.trans (Nat.mul_le_mul_left _ (grow D f k y (Nat.le_succ _))))
        exact le_of_eq (sum_congr rfl fun j hj => by rw [keep j (Nat.le_of_lt_succ (mem_range.mp hj))])
      · apply Nat.le_of_mul_le_mul_right _ (pos a)
        rw [mul_assoc L]
        refine le_trans ?_ (Nat.mul_le_mul_left L (incoming D f k pos (t+h) a y))
        rw [mul_sum]
        refine le_trans ?_ (sum_le_sum fun x _ => (ih x).2)
        rw [collect,eval,sum_mul]
        exact le_of_eq (sum_congr rfl fun j hj => by
          rw [mul_assoc,hit j (Nat.le_of_lt_succ (mem_range.mp hj))])

theorem bounds (p : Cert D f k b d L h C) (pos : ∀ a, 0 < k a) :
    ∃ A B : ℕ, ∀ t ≥ d+h,
      width D f k t ≤ b^t * (t+1)^d * A ∧
      b^t * (t+1)^d ≤ B * width D f k t := by
  let A := univ.sup fun y => ∑ j ∈ range (d+1), C j y
  let B := b^(d+h) * (d+h+1)^d * d.factorial * L
  refine ⟨A,B,fun t ht => ⟨Finset.sup_le_iff.mpr ?_,?_⟩⟩
  · intro y hy
    refine (sandwich p pos t y).1.trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_sup
      (f := fun y => ∑ j ∈ range (d+1), C j y) hy))
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.choose_le_pow t j).trans
      ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (Nat.succ_pos t) (Nat.le_of_lt_succ (mem_range.mp hj))))))
  · obtain ⟨y,hy⟩ := p.top
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    have low : b^n * ((n+1)^d) ≤ d.factorial * (L * width D f k (d+h+n)) := by
      have part : b^n * (n+d).choose d ≤ eval b d C (n+d) y := by
        have main := single_le_sum (f := fun j => b^(n+d) * (n+d).choose j * C j y)
          (fun _ _ => Nat.zero_le _) (self_mem_range_succ d)
        exact le_trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.base
          (Nat.le_add_right n d))).trans (Nat.le_mul_of_pos_right _ hy)) main
      have top := ((sandwich p pos (n+d) y).2.trans
        (Nat.mul_le_mul_left L (leWidth D f k _ y)))
      rw [show n+d+h = d+h+n by omega] at top
      have fac := (n+d).pow_sub_le_descFactorial d
      rw [Nat.descFactorial_eq_factorial_mul_choose,show n+d+1-d = n+1 by omega] at fac
      refine (Nat.mul_le_mul_left _ fac).trans ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (part.trans top)
    have add : d+h+n+1 ≤ (d+h+1)*(n+1) := by nlinarith
    rw [pow_add]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left add d)).trans ?_
    rw [mul_pow]
    unfold B
    calc
      _ = b^(d+h) * (d+h+1)^d * (b^n * (n+1)^d) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ low).trans (le_of_eq (by ring))

-- Three places. The first button sends A to B, the other sends B to C.
def chain (a : Bool) (x : Fin 3) : Fin 3 :=
  if a then (if x = 1 then 2 else x) else (if x = 0 then 1 else x)

def columns (j : ℕ) (x : Fin 3) := if j ≤ x.val then 1 else 0

theorem quadratic :
    ∃ A B : ℕ, ∀ t ≥ 2,
      width univ chain (fun _ => 1) t ≤ (t+1)^2 * A ∧
      (t+1)^2 ≤ B * width univ chain (fun _ => 1) t := by
  have c : Cert univ chain (fun _ => 1) 1 2 1 0 columns := by
    constructor
    · decide
    · decide
    · decide
    · exact ⟨2,by decide⟩
    · intro y; simp [need,columns]
    · intro y; simp [need,columns]
    · decide
    · decide
  simpa using bounds c (by intro; decide)

#print axioms sandwich
#print axioms bounds
#print axioms quadratic
end Degree
