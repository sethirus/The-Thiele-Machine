-- The point has an unanswered state and two answers. The outside may be any type.
namespace Spare

abbrev Dot := Option Bool

def lossless {X : Type u} (f : X → X) := ∀ a b, f a = f b → a = b

-- For the converse use classical equality only at the one designated entrance.
theorem exact {E : Type u} (start : E) (answer : Bool) :
    (∃ G : Dot × E → Dot × E, lossless G ∧
      (∀ b o, (G (some b, o)).1 = some b) ∧ (G (none, start)).1 = some answer) ↔
    (∃ k : E → E, lossless k ∧ ∃ hole, ∀ e, k e ≠ hole) := by
  constructor
  · rintro ⟨G, inj, fixed, enters⟩
    refine ⟨fun o => (G (some answer, o)).2, ?_, (G (none, start)).2, ?_⟩
    · intro a b eq
      exact congrArg Prod.snd (inj (some answer, a) (some answer, b)
        (Prod.ext ((fixed answer a).trans (fixed answer b).symm) eq))
    · intro a eq
      have h := inj (some answer, a) (none, start)
        (Prod.ext ((fixed answer a).trans enters.symm) eq)
      cases h
  · classical
    rintro ⟨k, inj, hole, miss⟩
    let G : Dot × E → Dot × E := fun
      | (none, o) => if o = start then (some answer, hole) else (none, o)
      | (some b, o) => (some b, if b = answer then k o else o)
    refine ⟨G, ?_, fun _ _ => rfl, by simp [G]⟩
    rintro ⟨_|b, x⟩ ⟨_|c, y⟩
    · by_cases hx : x = start <;> by_cases hy : y = start <;> simp [G, hx, hy]
    · by_cases hx : x = start
      · intro eq
        have same : answer = c := by simpa [G, hx] using congrArg Prod.fst eq
        subst c
        exact False.elim (miss y (by simpa [G, hx] using (congrArg Prod.snd eq).symm))
      · simp [G, hx]
    · by_cases hy : y = start
      · intro eq
        have same : b = answer := by simpa [G, hy] using congrArg Prod.fst eq
        subst b
        exact False.elim (miss x (by simpa [G, hy] using congrArg Prod.snd eq))
      · simp [G, hy]
    · intro eq
      have same : b = c := by simpa [G] using congrArg Prod.fst eq
      subst c
      have right := congrArg Prod.snd eq
      by_cases h : b = answer
      · exact Prod.ext rfl (inj x y (by simpa [G, h] using right))
      · exact Prod.ext rfl (by simpa [G, h] using right)

#print axioms exact
end Spare
