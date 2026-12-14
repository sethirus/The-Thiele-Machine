import SaveNote

/- Choose the controls in advance. Count every reset, including
   the possibility of a last partly stored note. -/
noncomputable section
open scoped Matrix MatrixMap
open Finset Majority Bank Move Round ClearNote NextVote SealedMemory PairTest Joined Delivery
namespace RefillRun
variable {l m t u n r : ℕ}

def can (p : Prob) (n r t : ℕ) (f : ℝ) :=
  ∃ (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (Λ : CPTPMap (Wire n) Safe) (bill : ℕ → ℕ),
    (∀ j, cost (Φ j) (bill j)) ∧ (∑ j ∈ range t, bill j) ≤ r ∧
      f ≤ readout p Φ (start enc) Λ t

theorem count (p : Prob) (enc : CPTPMap Safe (Wire n))
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (bill : ℕ → ℕ)
    (ok : ∀ j, cost (Φ j) (bill j)) : counted p Φ enc bill t := by
  intro j _
  rw [run_succ]
  exact realizes (ok j) _

theorem fixed (odd : Odd l) (u m : ℕ) :
    ∃ (Φ : ℕ → CPTPMap (Wire (l+m)) (Wire (l+m))) (bill : ℕ → ℕ),
      passes odd Φ u ∧ (∀ j, cost (Φ j) (bill j)) ∧
      (∑ j ∈ range (u+1), bill j) = u*(l-1)-m := by
  choose C c f using SaveNote.turn odd m
  let Φ := fun j => if j < u then C j else CPTPMap.id
  let bill := fun j => if j < u then NoteRoom.pay (l-1) m j else 0
  refine ⟨Φ,bill,⟨by simp [Φ],?_⟩,?_,?_⟩
  · intro j hj
    simpa only [Φ, if_pos hj] using f j
  · intro j
    by_cases hj : j < u
    · simpa only [Φ,bill,if_pos hj] using c j
    · simp only [Φ,bill,if_neg hj]
      exact ClearNote.idle
  · rw [sum_range_succ,show bill u = 0 by simp [bill],Nat.add_zero,← NoteRoom.total]
    apply sum_congr rfl
    intro j hj
    simp [bill,mem_range.mp hj]

set_option maxRecDepth 4096 in
theorem finite (odd : Odd l) (p : Prob) (tp : 0 < t) (live : l ≤ n)
    (supply : 1+t*(l-1) ≤ n+r) :
    can p n r t (1-(t:ℝ)*Majority.failure p l) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le live
  obtain ⟨Φ,bill,good,c,s⟩ := fixed odd u m
  refine ⟨put odd (fun _ : Fin m => false) ∅,Φ,final odd m,bill,c,?_,?_⟩
  · rw [s]
    have h := (NoteRoom.enough (n := l+m) (by omega) odd tp r).mpr supply
    rw [NoteRoom.total,Nat.succ_sub_one,Nat.add_sub_cancel_left] at h
    exact h
  · rw [Nat.cast_succ]
    exact NextVote.target odd Φ good p

#print axioms count
#print axioms fixed
#print axioms finite
end RefillRun
