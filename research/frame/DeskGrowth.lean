import DeskCritical
import DeskWave

/- The order of growth of the *rounded* exact width, uniformly in time
   after a finite delay. The exponential factor uses natural log units. -/
noncomputable section
open Finset OutsideRoom DeskRate DeskProfile DeskWave Real
namespace DeskGrowth
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {d : ℕ} {C : ℕ → S → ℝ} {R : S → ℝ} {a g : ℝ}

def scale (a : ℝ) (d t : ℕ) : ℝ := a^t * ((t+1)^d : ℕ)

theorem ceiling (h : Profile D f k a p d C R g) (pos : ∀ i, 0 < k i)
    (start : D.Nonempty) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, (width D f k t : ℝ) ≤ scale a d t * A := by
  let total (s : S) := ∑ j ∈ range (d+1), C j s
  let cost (s : S) := 2/(a-g) * total s + R s
  have pg : 0 < g := zero_lt_one.trans h.low
  have pa := pg.trans h.high
  have gap := sub_pos.mpr h.high
  have pn (s) : 0 ≤ total s := sum_nonneg fun j _ => h.lo j s
  have nonneg (y) : 0 ≤ cost y := add_nonneg
    (mul_nonneg (by positivity) (pn y)) (h.base y)
  refine ⟨1 + ∑ s, cost s,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun s _ => nonneg s),?_⟩
  intro t
  have ne : (univ : Finset S).Nonempty := ⟨start.choose,mem_univ _⟩
  obtain ⟨s,hs,hit⟩ := exists_mem_eq_sup _ ne (need D f k t)
  rw [width,hit]
  let w : ℝ := ((t+1)^d : ℕ)
  have one : 1 ≤ w := by unfold w; exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos t)
  have wn := zero_le_one.trans one
  have bound : wave d C t s ≤ w * total s := by
    unfold total wave
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (h.lo j s)
    exact Nat.cast_le.mpr ((Nat.choose_le_pow t j).trans
      ((Nat.pow_le_pow_left (Nat.le_succ t) j).trans
        (Nat.pow_le_pow_right (Nat.succ_pos t) (Nat.le_of_lt_succ (mem_range.mp hj)))))
  have small := nonneg s
  have first := mul_le_mul (size h t).2 bound ((h.lo 0 s).trans (lead h s t))
    (by positivity)
  have second := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ pg.le h.high.le t).trans
    (le_mul_of_one_le_right (pow_nonneg pa.le t) one)) (h.base s)
  have totalBound : cost s ≤ 1 + ∑ x, cost x :=
    (single_le_sum (f := cost) (fun x _ => nonneg x) hs).trans (le_add_of_nonneg_left zero_le_one)
  refine (upper h pos t s).trans ((add_le_add first second).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left totalBound (show 0 ≤ scale a d t from
    mul_nonneg (pow_nonneg pa.le _) wn))
  change _ ≤ a^t * w * (2/(a-g) * total s + R s)
  exact le_of_eq (by ring)

theorem floorBound (h : Profile D f k a p d C R g) (pos : ∀ i, 0 < k i) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ d + Fintype.card S,
      scale a d t ≤ B * width D f k t := by
  let n := Fintype.card S
  obtain ⟨L,lp,le⟩ := lower h pos
  obtain ⟨y,hy⟩ := h.top
  have pa := zero_lt_one.trans (h.low.trans h.high)
  let K : ℝ := (((d+n+1)^d : ℕ) : ℝ)
  have kp : 0 < K := by unfold K; positivity
  refine ⟨a^n * K * d.factorial * L / C d y, by positivity,fun t ht => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have bot := single_le_sum (f := fun i => ((j+d).choose i : ℝ) * C i y)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h.lo i y)) (self_mem_range_succ d)
  have main := ((mul_le_mul_of_nonneg_left bot (pow_nonneg pa.le (j+d))).trans
    (le (j+d) y)).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (leWidth D f k _ y)) lp.le)
  rw [show j+d+Fintype.card S = d+n+j by unfold n; omega] at main
  have fac := (j+d).pow_sub_le_descFactorial d
  rw [Nat.descFactorial_eq_factorial_mul_choose,show j+d+1-d = j+1 by omega] at fac
  have add : d+n+j+1 ≤ (d+n+1)*(j+1) := by nlinarith
  have rel : (↑((d+n+j+1)^d : ℕ) : ℝ) ≤ K * (d.factorial * ((j+d).choose d : ℝ)) := by
    have t := Nat.pow_le_pow_left add d
    rw [mul_pow] at t
    unfold K
    exact_mod_cast t.trans (Nat.mul_le_mul_left _ fac)
  change scale a d (d+n+j) ≤ _ * (width D f k (d+n+j) : ℝ)
  rw [scale,div_mul_eq_mul_div,le_div_iff₀ hy]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rel
    (pow_nonneg pa.le _)) hy.le).trans ?_
  have est := mul_le_mul_of_nonneg_left main
    (by positivity : 0 ≤ a^n * K * d.factorial)
  simp only [pow_add] at est ⊢
  linarith only [est]


theorem classification (pos : ∀ i, 0 < k i) (start : D.Nonempty) :
    ∃ (a : ℝ) (d : ℕ) (A B : ℝ),
      IsGreatest {b : ℝ | ∃ μ : ℂ, DeskSpectrum.Root D f k μ ∧ b = ‖μ‖} a ∧
      1 ≤ a ∧ d < Fintype.card S ∧ 0 < A ∧ 0 < B ∧
      ∀ t ≥ d + Fintype.card S,
        (width D f k t : ℝ) ≤ scale a d t * A ∧
        scale a d t ≤ B * (width D f k t : ℝ) := by
  obtain ⟨c,e⟩ := exists_rate D f k pos start
  have top := DeskSpectrum.maximum D f k pos start e
  rcases (DeskRate.nn D f k e).eq_or_lt with zero|pc
  · subst c
    rw [exp_zero] at top
    obtain ⟨d,dim,A,B,bounds⟩ := DeskCritical.classification D f k pos start e
    refine ⟨1,d,A+1,B+1,top,le_rfl,dim,by positivity,by positivity,fun t ht => ?_⟩
    have u := (bounds t ht).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ A))
    have l := (bounds t ht).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ B))
    rw [scale,one_pow,one_mul]
    exact ⟨by exact_mod_cast u,by exact_mod_cast l⟩
  · obtain ⟨p,d,C,R,g,h⟩ := profile D f k pos start e pc
    obtain ⟨A,pa,upper⟩ := ceiling h pos start
    obtain ⟨B,pb,lower⟩ := floorBound h pos
    exact ⟨_,d,A,B,top,(h.low.trans h.high).le,h.dim,pa,pb,fun t ht =>
      ⟨upper t,lower t ht⟩⟩

end DeskGrowth
#print axioms DeskGrowth.ceiling
#print axioms DeskGrowth.floorBound
#print axioms DeskGrowth.classification
