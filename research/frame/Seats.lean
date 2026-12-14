import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/- How many states does a working reset need? L resting starts,
   M moving starts, T protected presses. -/
namespace Seats
variable {L M T : ℕ}
abbrev Starts (L M : ℕ) := Fin L ⊕ Fin M
abbrev Room (L M T : ℕ) := Fin L ⊕ (Fin M × Fin (T+1))

def works {X : Type} (t : ℕ) (showZero : X → Prop)
    (button : X → X) (start : Starts L M → X) : Prop :=
  Function.Injective start ∧
  (∀ i, showZero (start (.inl i))) ∧
  (∀ i, button (start (.inl i)) = start (.inl i)) ∧
  (∀ i, ¬showZero (start (.inr i))) ∧
  (∀ x, showZero (button x)) ∧
  ∀ a b i j, i < t → j < t →
    button (button^[i] (start a)) = button (button^[j] (start b)) →
    button^[i] (start a) = button^[j] (start b)

def atTime (t : Fin (T+1)) : Starts L M → Room L M T
  | .inl i => .inl i
  | .inr i => .inr (i,t)

def zero : Room L M T → Prop
  | .inl _ => True
  | .inr (_,t) => 0 < t.val

def press (_h : 0 < L ∨ 0 < T) : Room L M T → Room L M T
  | .inl i => .inl i
  | .inr (i,t) =>
    if e : t.val < T then .inr (i, ⟨t.val+1, by omega⟩)
    else if f : 0 < L then .inl ⟨0,f⟩ else .inr (i, ⟨T,by omega⟩)

theorem itinerary (h : 0 < L ∨ 0 < T) (s : Starts L M) (i : ℕ) (hi : i ≤ T) :
    (press h)^[i] (atTime 0 s) = atTime ⟨i,by omega⟩ s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    cases s with
    | inl => rfl
    | inr => simp [press, atTime, show i < T by omega]

theorem build (h : 0 < L ∨ 0 < T) :
    works T zero (press h) (atTime (M := M) 0) ∧
    Fintype.card (Room L M T) = L+M+T*M := by
  refine ⟨⟨?_, fun _ => trivial, fun _ => rfl, fun _ => Nat.lt_irrefl 0, ?_, ?_⟩, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp [atTime]
  · rintro (i|⟨i,t⟩)
    · trivial
    · simp only [press]
      split
      · exact Nat.succ_pos _
      · split
        · trivial
        · exact h.resolve_left (by assumption)
  · intro a b i j hi hj
    rw [itinerary h a i hi.le, itinerary h b j hj.le]
    cases a <;> cases b <;> simp [press, atTime, hi, hj, Fin.mk.injEq]
  · simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_add, Nat.mul_comm T M, add_assoc, add_comm M (M*T)]

theorem noPress (m : ℕ) :
    works (L := 0) (M := m) 0 (fun x : Option (Fin m) => x = none)
      (fun _ => none) (Sum.elim Fin.elim0 some) ∧
    Fintype.card (Option (Fin m)) = m+1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩, by simp⟩
  · rintro (i|i) (j|j) <;> simp <;> first | exact Fin.elim0 i | exact Fin.elim0 j
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i
  · simp
  · intro a b i j hi
    omega

theorem empty (t : ℕ) :
    works (L := 0) (M := 0) t (fun _ : Fin 0 => True) id
      (Sum.elim id id) ∧ Fintype.card (Fin 0) = 0 := by
  refine ⟨⟨?_, fun _ => trivial, fun _ => rfl, fun i => Fin.elim0 i,
      fun _ => trivial, ?_⟩, by simp⟩
  · rintro (i|i) <;> exact Fin.elim0 i
  · rintro (i|i) <;> exact Fin.elim0 i

theorem bits (N B : ℕ) (h : 0 < N) :
    Real.logb 2 (N : ℝ) ≤ B ↔ N ≤ 2^B := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h),Real.rpow_natCast]
  norm_cast

#print axioms itinerary
#print axioms build
#print axioms noPress
#print axioms empty
#print axioms bits
end Seats
