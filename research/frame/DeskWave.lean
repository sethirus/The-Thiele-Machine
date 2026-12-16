import DeskProfile

noncomputable section
open OutsideRoom DeskRate DeskPolicy DeskDiscount DeskProfile DeskRational Finset
namespace DeskWave
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {d : ℕ} {C : ℕ → S → ℝ} {R : S → ℝ} {a g : ℝ}

def wave (d : ℕ) (C : ℕ → S → ℝ) (t : ℕ) (y : S) :=
  ∑ j ∈ range (d+1), (t.choose j : ℝ) * C j y

omit [Fintype I] in
theorem collect (f : I → S → S) (k : I → ℕ) (d : ℕ) (C : ℕ → S → ℝ)
    (y : S) (i : Option I) (t : ℕ) :
    pick f k y i (wave d C t) =
      ∑ j ∈ range (d+1), (t.choose j : ℝ) * pick f k y i (C j) := by
  cases i with
  | none => rfl
  | some x =>
    simp only [pick,DeskPolicy.row,wave]
    rw [sum_comm,div_eq_mul_inv,sum_mul]
    simp_rw [← mul_sum,div_eq_mul_inv,mul_assoc]

theorem shift (h : Profile D f k a p d C R g) (y : S) (t : ℕ) :
    pick f k y (p y) (wave d C t) = a * wave d C (t+1) y := by
  rw [collect]
  have eq : wave d C (t+1) y =
      ∑ j ∈ range (d+1), (t.choose j : ℝ) * (C j y + C (j+1) y) := by
    simp only [wave,mul_add,sum_add_distrib]
    rw [sum_range_succ' (f := fun j => ((t+1).choose j : ℝ) * C j y),
        sum_range_succ' (f := fun j => (t.choose j : ℝ) * C j y),
        sum_range_succ (f := fun j => (t.choose j : ℝ) * C (j+1) y)]
    simp only [h.endC,mul_zero,add_zero,Nat.choose_zero_right,Nat.choose_succ_succ',
      Nat.cast_add,add_mul,sum_add_distrib]
    ring
  rw [eq,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [h.step _ (Nat.le_of_lt_succ (mem_range.mp hj)),mul_left_comm]

theorem lead (h : Profile D f k a p d C R g) (y : S) (t : ℕ) :
    C 0 y ≤ wave d C t y := by
  have h0 := single_le_sum (f := fun j => (t.choose j : ℝ) * C j y)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (h.lo j y))
    (mem_range.mpr (Nat.succ_pos d))
  simpa [wave] using h0

theorem upperRow (h : Profile D f k a p d C R g) (y : S) (i : Option I) (t : ℕ) :
    pick f k y i (wave d C t) ≤ a * wave d C (t+1) y := by
  rw [← shift h,collect,collect]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (h.all _ (Nat.le_of_lt_succ (mem_range.mp hj)) y i) (Nat.cast_nonneg _)

omit [Fintype I] in
theorem orderRow (f : I → S → S) (k : I → ℕ) (y : S) (i : Option I)
    {x z : S → ℝ} (h : ∀ s, x s ≤ z s) : pick f k y i x ≤ pick f k y i z := by
  cases i with
  | none => exact h _
  | some i => exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j) (Nat.cast_nonneg _)

omit [Fintype I] in
theorem combine (f : I → S → S) (k : I → ℕ) (y : S) (i : Option I) (x z : S → ℝ) :
    pick f k y i (fun s => x s + z s) = pick f k y i x + pick f k y i z := by
  cases i with
  | none => rfl
  | some i => simp only [pick,DeskPolicy.row,sum_add_distrib,add_div]

def factor (a g : ℝ) (t : ℕ) := (2*a^t - g^t)/(a-g)

theorem size (h : Profile D f k a p d C R g) (t : ℕ) :
    a^t ≤ factor a g t ∧ factor a g t ≤ 2/(a-g) * a^t := by
  have pg : 0 < g := zero_lt_one.trans h.low
  have pa : 0 < a := pg.trans h.high
  have w := pow_le_pow_left₀ pg.le h.high.le t
  have gap := sub_pos.mpr h.high
  constructor
  · apply (le_div_iff₀ gap).mpr
    linarith [mul_le_mul_of_nonneg_left h.gap (pow_nonneg pa.le t)]
  · rw [factor,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) gap.le

def box (a g : ℝ) (d : ℕ) (C : ℕ → S → ℝ) (R : S → ℝ) (t : ℕ) (y : S) :=
  factor a g t * wave d C t y + g^t * R y

theorem cover (h : Profile D f k a p d C R g) (y : S) (i : Option I) (t : ℕ) :
    pick f k y i (box a g d C R t) + seed D f k y ≤ box a g d C R (t+1) y := by
  have pg : 0 < g := zero_lt_one.trans h.low
  have pa := pg.trans h.high
  have gap := sub_pos.mpr h.high
  have step : factor a g (t+1) = a * factor a g t + g^t := by
    unfold factor
    rw [pow_succ,pow_succ]
    field_simp
    ring
  have A := mul_le_mul_of_nonneg_left (upperRow h y i t)
    ((pow_nonneg pa.le t).trans (size h t).1)
  have B := mul_le_mul_of_nonneg_left (h.spare y i) (pow_nonneg pg.le t)
  have E := mul_le_mul_of_nonneg_left (lead h y (t+1)) (pow_nonneg pg.le t)
  have N := le_mul_of_one_le_left (show 0 ≤ seed D f k y from Nat.cast_nonneg _)
    (one_le_pow₀ h.low.le (n := t))
  unfold box
  rw [combine,multiply,multiply,step,pow_succ]
  linarith only [A,B,E,N]


theorem rounded (pos : ∀ i, 0 < k i) (t : ℕ) (y : S) (bound : ℝ)
    (ok : ∀ i, pick f k y i (fun x => need D f k t x) + seed D f k y ≤ bound) :
    (need D f k (t+1) y : ℝ) ≤ bound := by
  have z := ok none
  change (need D f k t y : ℝ) + _ ≤ _ at z
  have weak := (le_add_of_nonneg_right (show 0 ≤ seed D f k y from Nat.cast_nonneg _)).trans z
  have nn := (Nat.cast_nonneg _).trans weak
  by_cases live : 0 < need D f k (t+1) y
  swap
  · simpa [Nat.eq_zero_of_not_pos live] using nn
  have full : (1:ℝ) ≤ seed D f k y := by
    unfold seed
    exact_mod_cast DeskThreshold.accessible D f k pos _ _ live
  rw [need,Nat.cast_max,max_le_iff]
  refine ⟨weak,?_⟩
  by_cases buttons : (univ : Finset I).Nonempty
  swap
  · simpa [not_nonempty_iff_eq_empty.mp buttons] using nn
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup _ buttons (fun i =>
    ((∑ x ∈ univ.filter (fun x => f i x = y), need D f k t x) + k i - 1) / k i)
  rw [eq]
  let N := ∑ x ∈ univ.filter (fun x => f i x = y), need D f k t x
  have kp : (0:ℝ) < k i := by exact_mod_cast pos i
  have ceil : (↑((N+k i-1)/k i) : ℝ) * k i ≤ N + (k i : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (N+k i-1) (k i)).trans (Nat.sub_le _ _)
  have score := ok (some i)
  simp only [pick,DeskPolicy.row,← Nat.cast_sum] at score
  have hit := (div_le_iff₀ kp).mp (le_sub_iff_add_le.mpr score)
  change (N:ℝ) ≤ _ at hit
  apply le_of_mul_le_mul_right _ kp
  refine ceil.trans ?_
  linarith [mul_le_mul_of_nonneg_right full kp.le]

theorem upper (h : Profile D f k a p d C R g) (pos : ∀ i, 0 < k i) (t : ℕ) (y : S) :
    (need D f k t y : ℝ) ≤ box a g d C R t y := by
  induction t generalizing y with
  | zero =>
    have l : (need D f k 0 y : ℝ) ≤ seed D f k y :=
      Nat.cast_le.mpr (grow D f k y (Nat.zero_le _))
    refine l.trans ((h.init y).trans ?_)
    rw [box,pow_zero,one_mul,add_comm]
    exact add_le_add_left ((lead h y 0).trans
      (le_mul_of_one_le_left ((h.lo 0 y).trans (lead h y 0))
        (by simpa using (size h 0).1))) _
  | succ t ih =>
    exact rounded pos t y _ fun i =>
      (add_le_add_left (orderRow f k y i ih) _).trans (cover h y i t)

theorem follows (pos : ∀ i, 0 < k i) (t : ℕ) (y : S) (i : Option I) :
    pick f k y i (fun x => need D f k t x) ≤ (need D f k (t+1) y : ℝ) := by
  cases i with
  | none => exact Nat.cast_le.mpr (grow D f k y (Nat.le_succ t))
  | some i =>
    simp only [pick,DeskPolicy.row,← Nat.cast_sum]
    apply (div_le_iff₀ (by exact_mod_cast pos i : (0:ℝ) < k i)).mpr
    exact_mod_cast incoming D f k pos t i y

theorem lower (h : Profile D f k a p d C R g) (pos : ∀ i, 0 < k i) :
    ∃ L : ℝ, 0 < L ∧ ∀ t y, a^t * wave d C t y ≤
      L * need D f k (t+Fintype.card S) y := by
  let L := 1 + ∑ y, C 0 y
  have pl : 0 < L := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun y _ => h.lo 0 y)
  have pa := zero_lt_one.trans (h.low.trans h.high)
  refine ⟨L,pl,fun t => ?_⟩
  induction t with
  | zero =>
    intro y
    have eq : wave d C 0 y = C 0 y := by
      rw [wave,sum_range_succ']
      simp
    rw [pow_zero,one_mul,eq,zero_add]
    by_cases z : seed D f k y = 0
    · rw [h.support y z]; exact mul_nonneg pl.le (Nat.cast_nonneg _)
    have l : (1:ℝ) ≤ need D f k (Fintype.card S) y := by
      unfold seed at z
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (show need D f k _ y ≠ 0 by exact_mod_cast z)
    exact (single_le_sum (f := C 0) (fun s _ => h.lo 0 s) (mem_univ y)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right pl.le l))
  | succ t ih =>
    intro y
    have le := orderRow f k y (p y) ih
    rw [multiply,multiply,shift h] at le
    rw [pow_succ,mul_assoc,Nat.succ_add]
    exact le.trans (mul_le_mul_of_nonneg_left (follows pos _ _ _) pl.le)

end DeskWave
#print axioms DeskWave.collect
#print axioms DeskWave.shift
#print axioms DeskWave.lead
#print axioms DeskWave.upperRow
#print axioms DeskWave.orderRow
#print axioms DeskWave.combine
#print axioms DeskWave.size
#print axioms DeskWave.cover
#print axioms DeskWave.rounded
#print axioms DeskWave.upper
#print axioms DeskWave.follows
#print axioms DeskWave.lower
