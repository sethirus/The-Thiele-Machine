import DeskColumns
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
open Finset OutsideRoom DeskRate DeskPolicy DeskDiscount DeskColumns Real
namespace DeskProfile
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)
variable {m : ℕ} {a r : ℝ} {p : S → Option I} {v : ℕ → S → ℝ}

structure Profile (a : ℝ) (p : S → Option I) (d : ℕ) (C : ℕ → S → ℝ)
    (R : S → ℝ) (g : ℝ) : Prop where
  dim : d < Fintype.card S
  low : 1 < g
  high : g < a
  gap : a-g ≤ 1
  support : ∀ y, seed D f k y = 0 → C 0 y = 0
  init : ∀ y, seed D f k y ≤ R y + C 0 y
  base : ∀ y, 0 ≤ R y
  lo : ∀ j y, 0 ≤ C j y
  endC : ∀ y, C (d+1) y = 0
  top : ∃ y, 0 < C d y
  step : ∀ j ≤ d, ∀ y, pick f k y (p y) (C j) = a * (C j y + C (j+1) y)
  all : ∀ j ≤ d, ∀ y i, pick f k y i (C j) ≤ pick f k y (p y) (C j)
  spare : ∀ y i, pick f k y i R + seed D f k y ≤ g * R y + C 0 y

theorem extra (h : Chain D f k a p m v r) (ha : 1 < a) :
    ∃ (B g : ℝ), 0 < B ∧ 1 < g ∧ g < a ∧ a-g ≤ 1 ∧
    (∀ y, seed D f k y ≤ B * v (m+1) y + B * v m y) ∧
    ∀ y i, pick f k y i (fun x => B * v (m+1) x) + seed D f k y ≤
      g * (B * v (m+1) y) + B * v m y := by
  have pa : 0 < a := by linarith
  let B := 2*a/r
  have bp : 0 < B := div_pos (by positivity) h.strict
  have pay : B*r = 2*a := div_mul_cancel₀ _ h.strict.ne'
  let R := fun y => B * v (m+1) y
  have nn (y) : 0 ≤ R y := mul_nonneg bp.le (h.lower _ le_rfl y)
  let L := 1 + ∑ y, R y
  have l : 1 ≤ L := le_add_of_nonneg_right (sum_nonneg fun y _ => nn y)
  have pl : 0 < L := by linarith
  obtain ⟨g,hit,hi⟩ := exists_between (max_lt ha (sub_lt_self a (by positivity : 0 < 1/L)))
  obtain ⟨lo,close⟩ := max_lt_iff.mp hit
  have near : a-g ≤ 1/L := by linarith
  have ns (y) : 0 ≤ seed D f k y := Nat.cast_nonneg _
  have main (y i) : pick f k y i R + 2*a * seed D f k y ≤ a * R y + B * v m y := by
    unfold R
    rw [DeskRational.multiply]
    have t := mul_le_mul_of_nonneg_left (h.dominates _ le_rfl y i) bp.le
    have u := congrArg (B * ·) (h.last y)
    rw [← pay]
    linarith
  refine ⟨B,g,bp,lo,hi,near.trans (one_div_le_one_div_of_le zero_lt_one l |>.trans
    (by norm_num)),fun y => ?_,fun y i => ?_⟩
  · have t := main y none
    change R y + _ ≤ _ at t
    change _ ≤ R y + _
    apply le_of_mul_le_mul_left _ pa
    have pv := mul_nonneg bp.le (h.lower m (Nat.le_succ _) y)
    linarith [nn y,mul_nonneg pa.le (ns y),mul_le_mul_of_nonneg_right ha.le pv]
  · have slack : (a-g)*R y ≤ seed D f k y := by
      by_cases z : seed D f k y = 0
      · simp [R,h.dead y z,z]
      have unit : 1 ≤ seed D f k y := by
        unfold seed at z ⊢
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (show need D f k _ y ≠ 0 by exact_mod_cast z)
      have bnd : R y ≤ L :=
        (single_le_sum (f := R) (fun y _ => nn y) (mem_univ y)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact (mul_le_mul_of_nonneg_left bnd (sub_nonneg.mpr hi.le)).trans
        (((le_div_iff₀ pl).mp near).trans unit)
    change pick f k y i R + _ ≤ g * R y + _
    linarith [main y i,mul_le_mul_of_nonneg_right ha.le (ns y)]

theorem nonzero (pos : ∀ i, 0 < k i) (start : D.Nonempty) {c : ℝ}
    (e : Rate D f k c) (g : ℝ) (lg : 1 < g) (hg : g < exp c)
    (R u : S → ℝ) (lo : ∀ y, 0 ≤ u y)
    (init : ∀ y, seed D f k y ≤ R y + u y)
    (spare : ∀ y i, pick f k y i R + seed D f k y ≤ g * R y + u y) :
    ∃ y, 0 < u y := by
  by_contra! nz
  have eq (y) := le_antisymm (nz y) (lo y)
  have test : DeskThreshold.Test D f k (Fintype.card S) g := by
    refine ⟨R,fun y => ?_,fun i y => ?_⟩
    · simpa [eq] using init y
    · apply (div_le_iff₀ (by exact_mod_cast pos i : (0:ℝ) < k i)).mp
      apply le_sub_iff_add_le.mpr
      exact (spare y (some i)).trans_eq (by rw [eq,add_zero])
  have x := (DeskThreshold.finite D f k g pos start lg e).mp test
  exact (not_lt_of_ge hg.le) ((lt_log_iff_exp_lt (by linarith : 0 < g)).mp x)

theorem profile (pos : ∀ i, 0 < k i) (start : D.Nonempty) {c : ℝ}
    (e : Rate D f k c) (pc : 0 < c) :
    ∃ p d C R g, Profile D f k (exp c) p d C R g := by
  classical
  obtain ⟨p,m,v,r,h⟩ := columns D f k pos start e
  let b := exp c
  have hb : 1 < b := Real.one_lt_exp_iff.mpr pc
  have pb : 0 < b := exp_pos _
  obtain ⟨B,g,bp,lg,hg,gap,init,spare⟩ := extra D f k h hb
  let R := fun x => B * v (m+1) x
  let C := fun j y => B / b^j * v (m-j) y
  have eq (y) : C 0 y = B * v m y := by simp [C]
  have nn (j y) : 0 ≤ C j y := mul_nonneg (by positivity) (h.lower _ (by omega) y)
  let A := (range (m+1)).filter fun j => ∃ y, 0 < C j y
  have w : 0 ∈ A := by
    refine mem_filter.mpr ⟨by simp,nonzero D f k pos start e g lg hg R _ (nn 0) ?_ ?_⟩
    · intro y; rw [eq]; exact init y
    · intro y i; rw [eq]; exact spare y i
  let d := A.max' ⟨0,w⟩
  have hit : d ∈ A := max'_mem _ _
  have lt : d < m := by
    by_contra! bad
    obtain ⟨y,hy⟩ := (mem_filter.mp hit).2
    simp [C,Nat.sub_eq_zero_of_le bad,h.base] at hy
  refine ⟨p,d,C,R,g,lt.trans_le h.bound,lg,hg,gap,?_,?_,?_,nn,?_,(mem_filter.mp hit).2,?_,?_,?_⟩
  · intro y z; rw [eq,h.dead y z,mul_zero]
  · intro y; rw [eq]; exact init y
  · exact fun y => mul_nonneg bp.le (h.lower _ le_rfl y)
  · intro y
    by_contra! nz
    have next : d+1 ∈ A := mem_filter.mpr
      ⟨mem_range.mpr (by omega),y,lt_of_le_of_ne (nn _ _) (Ne.symm nz)⟩
    exact Nat.not_succ_le_self d (le_max' _ _ next)
  · intro j hj y
    have indexEq : m-j = m-(j+1)+1 := by omega
    unfold C
    rw [DeskRational.multiply,indexEq,← h.advance _ (by omega),pow_succ]
    change _ = b * _
    change _ * (b * _ + _) = _
    field_simp
  · intro j hj y i
    unfold C
    rw [DeskRational.multiply,DeskRational.multiply]
    exact mul_le_mul_of_nonneg_left (h.dominates _ (by omega) y i) (by positivity)
  · intro y i; rw [eq]; exact spare y i

end DeskProfile
#print axioms DeskProfile.extra
#print axioms DeskProfile.nonzero
#print axioms DeskProfile.profile
