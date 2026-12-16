import DeskGrowth

/- Use the very same degree for the rounded width and a resolvent
   comparison. At zero rate the initial column covers the whole seed. -/
noncomputable section
open DeskPolicy DeskRate DeskDiscount DeskProfile DeskGrowth OutsideRoom Finset Real
namespace DeskShape
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

structure Shape (a : ℝ) (p : S → Option I) (d : ℕ)
    (C : ℕ → S → ℝ) (R : S → ℝ) : Prop where
  dim : d < Fintype.card S
  scale : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t ≥ d + Fintype.card S,
      (width D f k t : ℝ) ≤ DeskGrowth.scale a d t * A ∧
      DeskGrowth.scale a d t ≤ B * width D f k t
  support : ∀ y, seed D f k y = 0 → ∀ j ≤ d, C j y = 0
  base : ∀ y, 0 ≤ R y
  lo : ∀ j y, 0 ≤ C j y
  endC : ∀ y, C (d+1) y = 0
  top : ∃ y, 0 < C d y
  step : ∀ j ≤ d, ∀ y, pick f k y (p y) (C j) = a * (C j y + C (j+1) y)
  all : ∀ j ≤ d, ∀ y i, pick f k y i (C j) ≤ pick f k y (p y) (C j)
  spare : ∀ y i, pick f k y i R + seed D f k y ≤ a * R y + C 0 y

theorem support (pos : ∀ a, 0 < k a) {a : ℝ} {p : S → Option I} {d : ℕ}
    {C : ℕ → S → ℝ} (pa : 0 < a)
    (base : ∀ y, seed D f k y = 0 → C 0 y = 0)
    (step : ∀ j ≤ d, ∀ y, pick f k y (p y) (C j) = a * (C j y + C (j+1) y)) :
    ∀ y, seed D f k y = 0 → ∀ j ≤ d, C j y = 0 := by
  intro y dead j
  induction j generalizing y with
  | zero => exact fun _ => base y dead
  | succ j ih =>
    intro hj
    have atZero : pick f k y (p y) (C j) = 0 := by
      cases p y with
      | none => exact ih y dead (by omega)
      | some i =>
        have upper (v : S → ℝ) (z : ∀ x, seed D f k x = 0 → v x = 0) :
            pick f k y (some i) v ≤ 0 :=
          (le_sup' (fun t => DeskPolicy.row f k y t v) (mem_univ (some i))).trans
            (stay D f k pos y dead v z)
        have h (x) (z : seed D f k x = 0) := ih x z (by omega)
        have neg := upper (fun x => -1 * C j x) (fun x z => by simp [h x z])
        rw [DeskRational.multiply] at neg
        exact le_antisymm (upper _ h) (by linarith)
    rw [step j (by omega),ih y dead (by omega),zero_add] at atZero
    exact (mul_eq_zero.mp atZero).resolve_left pa.ne'


theorem shape (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) :
    ∃ p d C R, Shape D f k (exp c) p d C R := by
  classical
  rcases (DeskRate.nn D f k e).eq_or_lt with zero|pc
  · subst c
    rw [exp_zero]
    obtain ⟨d,lt,L,F,h,init⟩ := DeskCritical.certificate D f k pos start e
    let C (j : ℕ) (y : S) := (F j y : ℝ)
    have rowBound (j) (hj : j ≤ d) (y) (i) :
        pick f k y i (C j) ≤ C j y + C (j+1) y := by
      cases i with
      | none => exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      | some a =>
        simp only [pick,DeskPolicy.row,C,← Nat.cast_sum]
        apply (div_le_iff₀ (by exact_mod_cast pos a : (0:ℝ) < k a)).mpr
        have le := h.pay a y j hj
        simp only [Degree.next,one_mul] at le
        exact_mod_cast le
    have att (y) : ∃ i, ∀ j ≤ d,
        pick f k y i (C j) = 1 * (C j y + C (j+1) y) := by
      rcases h.fill y with keep|⟨a,button⟩
      · refine ⟨none,fun j hj => ?_⟩
        have hit := keep j hj
        simp only [Degree.next,one_mul] at hit
        simp only [pick,C,one_mul]
        exact_mod_cast hit.symm
      · refine ⟨some a,fun j hj => ?_⟩
        simp only [pick,DeskPolicy.row,C,← Nat.cast_sum,one_mul]
        apply (div_eq_iff (by exact_mod_cast (pos a).ne' : (k a : ℝ) ≠ 0)).mpr
        have hit := button j hj
        simp only [Degree.next,one_mul] at hit
        exact_mod_cast hit.symm
    choose p reach using att
    have step (j) (hj : j ≤ d) (y) := reach y j hj
    refine ⟨p,d,C,fun _ => 0,lt,?_,support D f k pos one_pos ?_ step,
      fun _ => le_rfl,fun _ _ => Nat.cast_nonneg _,?_,?_,step,?_,?_⟩
    · obtain ⟨A,B,b⟩ := Degree.bounds h pos
      refine ⟨A+1,B+1,by positivity,by positivity,fun t ht => ?_⟩
      have u := (b t ht).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ A))
      have l := (b t ht).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ B))
      unfold DeskGrowth.scale
      exact ⟨by exact_mod_cast u,by exact_mod_cast l⟩
    · intro y z
      have dead : need D f k (Fintype.card S) y = 0 := by unfold seed at z; exact_mod_cast z
      simp [C,Nat.eq_zero_of_le_zero (show F 0 y ≤ 0 by simpa [dead] using h.found y)]
    · simp [C,h.ends]
    · obtain ⟨y,yh⟩ := h.top; exact ⟨y,by unfold C; exact_mod_cast yh⟩
    · intro j hj y i; rw [step j hj,one_mul]; exact rowBound j hj y i
    · intro y i
      have ge : seed D f k y ≤ C 0 y := Nat.cast_le.mpr (init y)
      cases i <;> simpa [pick,DeskPolicy.row] using ge
  · obtain ⟨p,d,C,R,g,h⟩ := profile D f k pos start e pc
    obtain ⟨A,pa,u⟩ := ceiling h pos start
    obtain ⟨B,pb,l⟩ := floorBound h pos
    refine ⟨p,d,C,R,h.dim,⟨A,B,pa,pb,fun t ht => ⟨u t,l t ht⟩⟩,
      support D f k pos (exp_pos _) h.support h.step,h.base,h.lo,h.endC,h.top,h.step,h.all,?_⟩
    exact fun y i => (h.spare y i).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right h.high.le (h.base y)) _)

end DeskShape
#print axioms DeskShape.support
#print axioms DeskShape.shape
