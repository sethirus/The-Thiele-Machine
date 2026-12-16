import DeskColumns

/- Integerizing the entire triangular array at once preserves all
   weak inequalities and all ties, including the retention choices. -/
noncomputable section
open Finset OutsideRoom DeskForever DeskDiscount DeskPolicy DeskColumns
namespace DeskRound

def Close (M : ℝ) (cost : ℕ) (x : ℝ) (u : ℕ) :=
  M * (x-u) ≤ cost ∧ M * (u-x) ≤ cost

variable {M x z : ℝ} {b c u w : ℕ}

theorem add (a : Close M b x u) (h : Close M c z w) : Close M (b+c) (x+z) (u+w) := by
  unfold Close at *
  push_cast
  constructor <;> linarith

theorem times (a : Close M b x u) (k : ℕ) : Close M (b*k) (x*k) (u*k) := by
  unfold Close at *
  push_cast
  constructor <;> linarith [mul_le_mul_of_nonneg_right a.1 (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right a.2 (Nat.cast_nonneg (α := ℝ) k)]

theorem total {S : Type} (A : Finset S) (v : S → ℝ) (C : S → ℕ)
    (h : ∀ y, Close M 1 (v y) (C y)) :
    Close M A.card (∑ y ∈ A, v y) (∑ y ∈ A, C y) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Close]
  | @insert y A hy ih =>
    rw [sum_insert hy,sum_insert hy,card_insert_of_notMem hy,add_comm A.card]
    exact add (h y) ih

theorem compare (a : Close M b x u) (h : Close M c z w)
    (big : (b:ℝ)+c < M) (le : x ≤ z) : u ≤ w := by
  by_contra! bad
  have low : (w:ℝ)+1 ≤ u := by exact_mod_cast bad
  have positive : 0 < M := lt_of_le_of_lt (by positivity) big
  linarith only [a.2,h.1,big,mul_le_mul_of_nonneg_left le positive.le,
    mul_le_mul_of_nonneg_left low positive.le]

theorem equal (a : Close M b x u) (h : Close M c z w)
    (big : (b:ℝ)+c < M) (eq : x = z) : u = w :=
  le_antisymm (compare a h big eq.le) (compare h a (by rwa [add_comm]) eq.ge)

theorem exactNat (n : ℕ) : Close M 0 n n := by simp [Close]

variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {m : ℕ} {v : ℕ → S → ℝ} {r : ℝ}

theorem approximate (h : Chain D f k 1 p m v r) (N : ℕ) (big : 1 < N) :
    ∃ (s : ℝ) (U : ℕ → S → ℕ), 0 < s ∧ 1 ≤ s*r ∧
      ∀ j ≤ m, ∀ y, Close N 1 (s * v j y) (U j y) := by
  let f0 (i : Fin (m+1) × S) := v i.1 i.2 / r
  have low (i) : 0 ≤ f0 i := div_nonneg
    (h.lower _ (Nat.le_of_lt i.1.isLt) i.2) h.strict.le
  obtain ⟨u,q,hq,close⟩ := nearby f0 low N big
  let U (j : ℕ) (y) := if hj : j ≤ m then u (⟨j,by omega⟩, y) else 0
  refine ⟨q/r,U,div_pos (by linarith) h.strict, by rwa [div_mul_cancel₀ _ h.strict.ne'],?_⟩
  intro j hj y
  let i : Fin (m+1) × S := (⟨j,by omega⟩,y)
  have eq : q/r * v j y = q * f0 i := by simp [f0,i,div_mul_eq_mul_div,mul_div_assoc]
  rw [eq,show U j y = u i from dif_pos hj]
  simp only [Close,Nat.cast_one]
  exact ⟨(close i).1.le,(close i).2.le⟩

structure Whole (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (m : ℕ) (U : ℕ → S → ℕ) : Prop where
  base : ∀ y, U 0 y = 0
  dead : ∀ y, seed D f k y = 0 → ∀ j ≤ m, U j y = 0
  init : ∀ y, need D f k 0 y ≤ U m y
  pay : ∀ j < m, ∀ a y, (∑ x ∈ univ.filter (fun x => f a x = y), U (j+1) x)
      ≤ (U (j+1) y + U j y) * k a
  fill : ∀ y, (∀ j < m, U j y = 0) ∨ ∃ a, ∀ j < m,
      (U (j+1) y + U j y) * k a =
        ∑ x ∈ univ.filter (fun x => f a x = y), U (j+1) x

theorem whole (pos : ∀ a, 0 < k a) (h : Chain D f k 1 p m v r) :
    ∃ U, Whole D f k m U := by
  let N := Fintype.card S + 2 * univ.sup k + 2
  have big : 1 < N := by unfold N; omega
  have one : (1:ℝ) < N := by exact_mod_cast big
  obtain ⟨s,U,ps,sr,close⟩ := approximate h N big
  have erase (j) (hj : j ≤ m) (y) (hy : v j y = 0) : U j y = 0 :=
    equal (close j hj y) (exactNat 0) (by simpa using one) (by simp [hy])
  have step (j) (hj : j < m) (a) (y) :
      (∑ x ∈ univ.filter (fun x => f a x = y), U (j+1) x) ≤
      (U (j+1) y + U j y) * k a ∧
      (p y = some a → (U (j+1) y + U j y) * k a =
        ∑ x ∈ univ.filter (fun x => f a x = y), U (j+1) x) := by
    let A := univ.filter (fun x => f a x = y)
    have cost : (A.card : ℝ) + ↑((1+1)*k a) < N := by
      have ka : k a ≤ univ.sup k := le_sup (mem_univ a)
      have hi := card_le_univ A
      have w : A.card + (1+1)*k a < N := by unfold N; omega
      exact_mod_cast w
    have l := total A _ _ (close (j+1) hj)
    have u := times (add (close (j+1) hj y) (close j hj.le y)) (k a)
    have eq : s * v (j+1) y + s * v j y = s * pick f k y (p y) (v (j+1)) := by
      simpa [mul_add] using congrArg (s * ·) (h.advance j hj y)
    have formula : (∑ x ∈ A, s * v (j+1) x) =
        (s * pick f k y (some a) (v (j+1))) * k a := by
      rw [← mul_sum,mul_assoc]
      exact congrArg (s * ·) (div_mul_cancel₀ _
        (by exact_mod_cast (pos a).ne' : (k a : ℝ) ≠ 0)).symm
    constructor
    · apply compare l u cost
      rw [formula,eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.dominates _ (by omega) y _) ps.le) (Nat.cast_nonneg _)
    · intro hit
      apply Eq.symm
      apply equal l u cost
      rw [formula,eq,hit]
  refine ⟨U,fun y => erase 0 (Nat.zero_le _) y (h.base y),
    fun y dead j hj => erase j hj y (h.dead y dead j),?_,
    fun j hj a y => (step j hj a y).1,?_⟩
  · intro y
    apply compare (exactNat _) (close m le_rfl y) (by simpa using one)
    have low : (need D f k 0 y : ℝ) ≤ seed D f k y := by
      unfold seed
      exact_mod_cast grow D f k y (Nat.zero_le _)
    refine low.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) sr).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (critical D f k h y) ps.le
  · intro y
    cases hit : p y with
    | none =>
      left
      intro j hj
      apply erase j hj.le y
      have e := h.advance j hj y
      simpa [hit,pick] using e
    | some a => exact Or.inr ⟨a,fun j hj => (step j hj a y).2 hit⟩

end DeskRound
#print axioms DeskRound.add
#print axioms DeskRound.times
#print axioms DeskRound.total
#print axioms DeskRound.compare
#print axioms DeskRound.equal
#print axioms DeskRound.exactNat
#print axioms DeskRound.approximate
#print axioms DeskRound.whole
