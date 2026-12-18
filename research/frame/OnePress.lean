import OutsideRoom

/-!
One press of the room law of row 92d.

`Forced.v` proves in Coq that a press can be told apart by `k` ticket
choices exactly when no state receives more than `k` states
(`the_tickets_a_press_needs`). This file proves the same count from the
room law in Lean: start the law from every state, allow one press and one
row of outside room, and a working wiring exists exactly when every button
sends at most `k a` states to any one state.
-/

open Finset

namespace OutsideRoom

variable {S I : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I]

omit [Nonempty S] in
/-- From every state, after no press, each state needs one row. -/
lemma need_zero_all (f : I → S → S) (k : I → ℕ) (x : S) :
    need (univ : Finset S) f k 0 x = 1 := by
  simp [need]

/-- One press from every state, one row of outside room: the law of row
92d holds exactly when no button sends more than its ticket count of
states to one state. -/
theorem one_press_needs_the_fan (f : I → S → S) (k : I → ℕ) (pos : ∀ a, 0 < k a) :
    (∃ F, Works (univ : Finset S) f k 1 1 F) ↔
      ∀ a y, (univ.filter fun x => f a x = y).card ≤ k a := by
  rw [exact_room (univ : Finset S) f k pos univ_nonempty 1 1]
  have one : ∀ y, need (univ : Finset S) f k 1 y =
      max 1 (univ.sup fun a => ((univ.filter fun x => f a x = y).card + k a - 1) / k a) := by
    intro y
    simp only [need, mem_univ, if_true, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  constructor
  · intro h a y
    have hy := h y
    rw [one, max_le_iff, Finset.sup_le_iff] at hy
    have := hy.2 a (mem_univ a)
    rw [divide (pos a)] at this
    simpa using this
  · intro h y
    rw [one, max_le_iff, Finset.sup_le_iff]
    refine ⟨le_rfl, fun a _ => ?_⟩
    rw [divide (pos a)]
    simpa using h a y

end OutsideRoom

#print axioms OutsideRoom.one_press_needs_the_fan
