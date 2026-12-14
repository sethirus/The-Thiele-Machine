import ReaderMemory

/- Give the minimum as an attainable count over whole schedules,
   including any reader changes from morning to morning. -/
noncomputable section
open Majority Alarm DropLast Finset
namespace Bill

def possible (p : Prob) (n t : ℕ) : Set ℝ :=
  {v | ∃ a : ℕ → Card, (∀ j < t, (a j).n = n) ∧ errors p a t = v}

theorem least {p : Prob} {n l : ℕ} {i : Option (Fin n)} (hp : 0 < (p:ℝ))
    (lt : (p:ℝ) < 1/2) (h : applies l i) (t : ℕ) :
    IsLeast (possible p n t) ((t:ℝ)*Majority.failure p l) := by
  constructor
  · refine ⟨fun _ => CardExact.card h, fun _ _ => rfl, ?_⟩
    have e : falseAlarm p (CardExact.card h) = Majority.failure p l := CardExact.ring h p
    simp only [errors,e,sum_const,card_range,nsmul_eq_mul]
  · rintro v ⟨a,w,rfl⟩
    have cost (j : ℕ) (hj : j ∈ range t) :
        Majority.failure p l ≤ falseAlarm p (a j) :=
      CardExact.minimum hp lt h _ (w j (mem_range.mp hj))
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum cost

#print axioms least
end Bill
