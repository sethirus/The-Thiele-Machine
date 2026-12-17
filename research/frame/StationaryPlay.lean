import DeskShape

/- One unrounded stationary product suffices within a constant factor
   of all adaptive products and the rounded desk at every horizon. -/
noncomputable section
open Finset OutsideRoom DeskRate DeskPolicy DeskDiscount DeskShape DeskGrowth
  DeskWave DeskRational Real
namespace StationaryPlay
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {d : ℕ} {C : ℕ → S → ℝ} {R : S → ℝ} {a : ℝ}

def unit (D : Finset S) (f : I → S → S) (k : I → ℕ) (y : S) : ℝ :=
  if seed D f k y = 0 then 0 else 1

def play (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (q : ℕ → S → Option I) : ℕ → S → ℝ
  | 0 => unit D f k
  | t+1 => fun y => pick f k y (q t y) (play D f k q t)

theorem adaptive (pos : ∀ i, 0 < k i) (q : ℕ → S → Option I) (t : ℕ) :
    ∀ y, play D f k q t y ≤ (need D f k (t+Fintype.card S) y : ℝ) := by
  induction t with
  | zero =>
    intro y
    simp only [play, unit, zero_add, seed]
    split
    · exact Nat.cast_nonneg _
    · next h =>
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (show need D f k (Fintype.card S) y ≠ 0 by exact_mod_cast h)
  | succ t ih =>
    intro y
    rw [play, Nat.succ_add]
    exact (orderRow f k y (q t y) ih).trans (follows pos _ _ _)

theorem shift (h : Shape D f k a p d C R) (y : S) (t : ℕ) :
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

theorem dominate (h : Shape D f k a p d C R) :
    ∃ L : ℝ, 0 < L ∧ ∀ t y, a^t * wave d C (t+d) y ≤
      L * play D f k (fun _ => p) t y := by
  have nn (y) : 0 ≤ wave d C d y :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (h.lo j y)
  let L := 1 + ∑ y, wave d C d y
  have pl : 0 < L := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun y _ => nn y)
  refine ⟨L, pl, fun t => ?_⟩
  induction t with
  | zero =>
    intro y
    simp only [pow_zero, one_mul, zero_add, play, unit]
    split
    · next z =>
      rw [mul_zero]
      exact le_of_eq (sum_eq_zero fun j hj => by
        rw [h.support y z j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_zero])
    · rw [mul_one]
      exact (single_le_sum (f := wave d C d) (fun s _ => nn s) (mem_univ y)).trans
        (le_add_of_nonneg_left zero_le_one)
  | succ t ih =>
    intro y
    have le := orderRow f k y (p y) ih
    rw [multiply, multiply, shift h] at le
    rw [pow_succ, mul_assoc, Nat.succ_add, play]
    exact le

theorem stationary (h : Shape D f k a p d C R) (pa : 0 < a) :
    ∃ y K, seed D f k y ≠ 0 ∧ 0 < K ∧ ∀ t, (width D f k (t+Fintype.card S) : ℝ) ≤
      K * play D f k (fun _ => p) t y := by
  let n := Fintype.card S
  obtain ⟨A,_,ha,_,bounds⟩ := h.scale
  obtain ⟨L,hl,le⟩ := dominate h
  obtain ⟨y,hy⟩ := h.top
  let K : ℝ := (((d+n+1)^d : ℕ) : ℝ)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨y, a^(d+n) * K * d.factorial * L * A / C d y,
    fun z => hy.ne' (h.support y z d le_rfl), by positivity, fun t => ?_⟩
  have bot := single_le_sum (f := fun i => ((t+d).choose i : ℝ) * C i y)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h.lo i y)) (self_mem_range_succ d)
  have main := (mul_le_mul_of_nonneg_left bot (pow_nonneg pa.le t)).trans (le t y)
  have fac := (t+d).pow_sub_le_descFactorial d
  rw [Nat.descFactorial_eq_factorial_mul_choose,show t+d+1-d = t+1 by omega] at fac
  have add : d+n+t+1 ≤ (d+n+1)*(t+1) := by nlinarith
  have rel : (↑((d+n+t+1)^d : ℕ) : ℝ) ≤ K * (d.factorial * ((t+d).choose d : ℝ)) := by
    have u := Nat.pow_le_pow_left add d
    rw [mul_pow] at u
    unfold K
    exact_mod_cast u.trans (Nat.mul_le_mul_left _ fac)
  have mono : width D f k (t+Fintype.card S) ≤ width D f k (d+n+t) :=
    Finset.sup_le fun x _ => (grow D f k x (by unfold n; omega)).trans (leWidth D f k _ x)
  refine (Nat.cast_le.mpr mono).trans ((bounds (d+n+t) (by unfold n; omega)).1.trans ?_)
  unfold DeskGrowth.scale
  rw [div_mul_eq_mul_div,le_div_iff₀ hy]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rel (pow_nonneg pa.le _)) ha.le) hy.le).trans ?_
  have est := mul_le_mul_of_nonneg_left main
    (by positivity : 0 ≤ a^(d+n) * K * d.factorial * A)
  rw [pow_add]
  linarith only [est]

theorem comparison (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (pos : ∀ i, 0 < k i) (start : D.Nonempty) :
    ∃ (p : S → Option I) (y : S) (K : ℝ), seed D f k y ≠ 0 ∧ 0 < K ∧
      ∀ (t : ℕ) (q : ℕ → S → Option I) (s : S),
        play D f k q t s ≤ (width D f k (t+Fintype.card S) : ℝ) ∧
        (width D f k (t+Fintype.card S) : ℝ) ≤ K * play D f k (fun _ => p) t y := by
  obtain ⟨c,e⟩ := exists_rate D f k pos start
  obtain ⟨p,d,C,R,h⟩ := shape D f k pos start e
  obtain ⟨y,K,live,hk,all⟩ := stationary h (exp_pos c)
  exact ⟨p,y,K,live,hk,fun t q s =>
    ⟨(adaptive pos q t s).trans (Nat.cast_le.mpr (leWidth D f k _ s)),all t⟩⟩


theorem overhead (pos : ∀ i, 0 < k i) (start : D.Nonempty) (t m : ℕ) :
    width D f k (t+m) ≤ Fintype.card S ^ m * width D f k t := by
  have one : 1 ≤ Fintype.card S := by
    obtain ⟨s, _⟩ := start
    exact Fintype.card_pos_iff.mpr ⟨s⟩
  induction m with
  | zero => simp
  | succ m ih =>
    let b := width D f k (t+m)
    have step : width D f k (t+m+1) ≤ Fintype.card S * b := by
      apply Finset.sup_le
      intro y _
      rw [need]
      refine max_le ((leWidth D f k _ y).trans (Nat.le_mul_of_pos_left b one))
        (Finset.sup_le fun i _ => (divide (pos i)).mpr ?_)
      apply le_trans _ (Nat.le_mul_of_pos_right _ (pos i))
      have pool : (∑ x ∈ univ.filter (fun x => f i x = y), need D f k (t+m) x)
          ≤ ∑ x : S, need D f k (t+m) x :=
        sum_le_sum_of_subset (filter_subset _ _)
      refine pool.trans ?_
      have upper := sum_le_sum (s := (univ : Finset S))
        (fun x _ => leWidth D f k (t+m) x)
      simpa [b] using upper
    rw [Nat.add_succ, pow_succ', mul_assoc]
    exact step.trans (Nat.mul_le_mul_left _ ih)

theorem sameTime (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (pos : ∀ i, 0 < k i) (start : D.Nonempty) :
    ∃ (p : S → Option I) (y : S) (K : ℝ), seed D f k y ≠ 0 ∧ 0 < K ∧
      ∀ (t : ℕ) (q : ℕ → S → Option I) (s : S),
        play D f k q t s ≤ (Fintype.card S : ℝ) ^ Fintype.card S * width D f k t ∧
        (width D f k t : ℝ) ≤ K * play D f k (fun _ => p) t y := by
  obtain ⟨p,y,K,live,hk,bounds⟩ := comparison D f k pos start
  refine ⟨p,y,K,live,hk,fun t q s => ?_⟩
  have mono : width D f k t ≤ width D f k (t+Fintype.card S) :=
    Finset.sup_le fun x _ => (grow D f k x (Nat.le_add_right _ _)).trans (leWidth D f k _ x)
  exact ⟨(bounds t q s).1.trans (by exact_mod_cast overhead pos start t (Fintype.card S)),
         (Nat.cast_le.mpr mono).trans (bounds t q s).2⟩

-- On the unrounded column one changing sequence realizes every prefix
-- maximum. The sequence can depend on the initial column.
def envelope (D : Finset S) (f : I → S → S) (k : I → ℕ) : ℕ → S → ℝ
  | 0 => unit D f k
  | t+1 => fun y => univ.sup' univ_nonempty fun i =>
      pick f k y i (envelope D f k t)

theorem simultaneous (D : Finset S) (f : I → S → S) (k : I → ℕ) :
    ∃ q, (∀ t, play D f k q t = envelope D f k t) ∧
      ∀ r t, play D f k r t ≤ play D f k q t := by
  have opt (t : ℕ) (y : S) : ∃ i,
      envelope D f k (t+1) y = pick f k y i (envelope D f k t) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty
      (fun j => pick f k y j (envelope D f k t))
    exact ⟨i, hi⟩
  choose q hq using opt
  have exactPlay (t : ℕ) : play D f k q t = envelope D f k t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext y
      rw [play, ih]
      exact (hq t y).symm
  refine ⟨q, exactPlay, ?_⟩
  intro r t
  rw [exactPlay]
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    intro y
    refine (orderRow f k y (r t y) ih).trans ?_
    exact le_sup' (fun j => pick f k y j (envelope D f k t)) (mem_univ (r t y))

-- Multiplying all rows by the same factor includes the retention row.
def rescaled (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (b : ℕ) (q : ℕ → S → Option I) : ℕ → S → ℝ
  | 0 => unit D f k
  | t+1 => fun y => b * pick f k y (q t y) (rescaled D f k b q t)

theorem clearRows (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (b : ℕ) (q : ℕ → S → Option I) (t : ℕ) :
    rescaled D f k b q t = fun y => (b : ℝ)^t * play D f k q t y := by
  induction t with
  | zero => simp [rescaled, play]
  | succ t ih =>
    funext y
    simp only [rescaled, ih, play, pow_succ']
    cases q t y with
    | none => simp only [pick, mul_assoc]
    | some i =>
      simp only [pick, DeskPolicy.row, ← Finset.mul_sum, mul_div_assoc, mul_assoc]

end StationaryPlay
#print axioms StationaryPlay.adaptive
#print axioms StationaryPlay.shift
#print axioms StationaryPlay.dominate
#print axioms StationaryPlay.stationary
#print axioms StationaryPlay.comparison
#print axioms StationaryPlay.overhead
#print axioms StationaryPlay.sameTime
#print axioms StationaryPlay.simultaneous
#print axioms StationaryPlay.clearRows
