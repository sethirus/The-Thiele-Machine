import CollectiveStation

/- Count a path backwards from the present. Its weight factors in
   forward order. Crossing events themselves need not be independent. -/
noncomputable section
open Finset CollectiveStation CollectiveOptimum CollectiveWires CollectiveLists
  CollectiveReadout CollectiveHistory CollectiveWash AgeEcho
namespace CollectivePaths
variable {k n d : ℕ} {q : ℝ} {g : Equiv.Perm (Joint k n)}
  {enough : 3 ≤ k} {odd : Odd n} {b : Bool} {p : Joint k n → ℝ}

def weight (odd : Odd n) (k : ℕ) (q : ℝ) (μ : Word n → ℝ) :
    (d : ℕ) → CollectiveReadout.Path n d → ℝ
  | 0, x => μ (x 0)
  | d+1, x => weight odd k q μ d (Fin.tail x) * law q (compress odd k (x 1)) (x 0)

def single : Word n ≃ CollectiveReadout.Path n 0 where
  toFun x _ := x
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by funext i; exact congrArg z (by clear enough; omega)

theorem first (odd : Odd n) (k : ℕ) (q : ℝ) (μ : Word n → ℝ) (f : CollectiveReadout.Path n 0 → ℝ) :
    (∑ x, weight odd k q μ 0 x * f x) = ∑ y, μ y * f (single y) := by
  rw [← Equiv.sum_comp single]; rfl

theorem more (odd : Odd n) (k : ℕ) (q : ℝ) (μ : Word n → ℝ) (f : CollectiveReadout.Path n (d+1) → ℝ) :
    (∑ x, weight odd k q μ (d+1) x * f x) =
      ∑ z : CollectiveReadout.Path n d, weight odd k q μ d z *
        ∑ y, law q (compress odd k (z 0)) y * f (Fin.cons y z) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+2) => Word n)),Fintype.sum_prod_type,sum_comm]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,Fin.tail_cons,Fin.cons_zero,
    show (1 : Fin (d+2)) = Fin.succ 0 by rfl,Fin.cons_succ,mul_sum,mul_assoc]

theorem slice (works : executes enough odd g)
    (eq : update q g enough (true,b) p = p) (i : Fin (d+1)) (f : Word n → ℝ) :
    (∑ x, weight odd k q (dist b p) d x * f (x i)) = ∑ y, dist b p y * f y := by
  induction d generalizing f with
  | zero => rw [first]; rfl
  | succ d ih =>
    rw [more]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (ih 0 (fun z => ∑ y, law q (compress odd k z) y * f y)).trans
        (stationary works eq f).symm
    | succ j =>
      simp only [Fin.cons_succ,← sum_mul,CollectiveWash.unit,one_mul]
      exact ih j f

theorem nonnegative (lo : 0 < q) (hi : q < 1) (odd : Odd n) (k : ℕ)
    {μ : Word n → ℝ} (h : Law μ) (x : CollectiveReadout.Path n d) : 0 ≤ weight odd k q μ d x := by
  induction d with
  | zero => exact h.1 _
  | succ d ih =>
    rw [weight]
    refine mul_nonneg (ih _) (prod_nonneg fun i _ => ?_)
    unfold bit vote
    split <;> split <;> linarith

def history (lo : 0 < q) (hi : q < 1) (works : executes enough odd g)
    (hp : Law p) (eq : update q g enough (true,b) p = p) (d : ℕ) : Record n k d q where
  μ _ := dist b p
  prob _ := (prob b hp).1
  total _ := (prob b hp).2
  prepare := compress odd k
  leading x := (prepares odd k x).1
  position x := (prepares odd k x).2
  wash _ y := by
    simpa using stationary works eq (fun z => if y = z then 1 else 0)
  weight := weight odd k q (dist b p) d
  valid := nonnegative lo hi odd k (prob b hp)
  full := by
    simpa [(prob b hp).2] using slice (d := d) works eq 0 (fun _ => 1)
  marginal i f := slice works eq i (fun z => f (excess z))

theorem sign (odd : Odd n) (x : Word n) :
    (lists odd x).1 = decide (excess x < 0) := by
  cases h : (lists odd x).1
  · simp [leading odd x h]
  · have hn : 0 < n := by obtain ⟨_,rfl⟩ := odd; omega
    have v : n < 2*(minus n x).card := by
      change (Majority.vote odd (minus n x)).1 = true at h
      unfold Majority.vote at h
      split at h
      · contradiction
      · obtain ⟨_,e⟩ := odd; omega
    have s : Real.sqrt n * excess x < 0 := by
      rw [margin hn x]; exact sub_neg.mpr (by exact_mod_cast v)
    exact (decide_eq_true (lt_of_not_ge (fun a =>
      (not_le_of_gt s) (mul_nonneg (Real.sqrt_nonneg _) a)))).symm

theorem parity (x : CollectiveReadout.Path n d) (y : Word n) :
    wrong (d := d+1) (Fin.cons y x) = (wrong x ^^ decide (excess y < 0)) := by
  unfold wrong
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  split <;> rename_i h <;> simp [h]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

def current (b : Bool) (x : CollectiveReadout.Path n d) : Word n :=
  relative (b ^^ ((decide (excess (x 0) < 0)) ^^ wrong x)) (x 0)

theorem pole (odd : Odd n) (b : Bool) (x : CollectiveReadout.Path n d) :
    (lists odd (current b x)).1 = (b ^^ wrong x) := by
  rw [current,turn,sign]
  simp [Bool.xor_comm,Bool.xor_left_comm]

theorem nextWord (b : Bool) (x : CollectiveReadout.Path n d) (y : Word n) :
    current b (d := d+1) (Fin.cons y x) = relative (b ^^ wrong x) y := by
  rw [current,parity,Fin.cons_zero]
  simp [Bool.xor_comm,Bool.xor_left_comm]

theorem joint (works : executes enough odd g)
    (d : ℕ) (f : Word n → ℝ) :
    read (run q g enough p d) f =
      ∑ x, weight odd k q (dist b p) d x * f (current b x) := by
  induction d generalizing f with
  | zero =>
    rw [first,run]
    have t := test b p (fun x => f (relative b x))
    simp only [show ∀ x : Bits n, relative b (relative b x) = x from (flip b).left_inv] at t
    rw [← t]
    apply sum_congr rfl
    intro x _
    by_cases h : excess x < 0 <;> simp [current,wrong,single,h]
  | succ d ih =>
    rw [run,advance works,ih,more]
    simp only [target,Bool.false_eq_true,if_false,nextWord,pole]
    simp only [current,same]
end CollectivePaths
#print axioms CollectivePaths.first
#print axioms CollectivePaths.more
#print axioms CollectivePaths.slice
#print axioms CollectivePaths.nonnegative
#print axioms CollectivePaths.sign
#print axioms CollectivePaths.parity
#print axioms CollectivePaths.pole
#print axioms CollectivePaths.nextWord
#print axioms CollectivePaths.joint
