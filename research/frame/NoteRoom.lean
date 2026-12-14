import Majority

/- A note has w bits. Start with m spare slots, use a new one
   whenever possible, and wipe the rest. Number the slots by the
   time of use, so a single note can cross the boundary. -/
open Finset
namespace NoteRoom

def free (w m j : ℕ) := m - j*w
def save (w m j : ℕ) := min w (free w m j)
def pay (w m j : ℕ) := w - save w m j

theorem amounts (w m j : ℕ) :
    save w m j + pay w m j = w ∧
    free w m (j+1) + save w m j = free w m j ∧
    (j+1)*w-m = (j*w-m) + pay w m j := by
  unfold pay save free
  rw [Nat.succ_mul]
  omega

theorem total (w m u : ℕ) : ∑ j ∈ range u, pay w m j = u*w-m := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, ih]
    exact (amounts w m u).2.2.symm

theorem enough {l n t : ℕ} (live : l ≤ n) (odd : Odd l) (pos : 0 < t) (r : ℕ) :
    (∑ j ∈ range (t-1), pay (l-1) (n-l) j ≤ r) ↔ 1+t*(l-1) ≤ n+r := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h := odd.pos
  rw [total,Nat.succ_sub_one,Nat.succ_mul]
  omega

/-- Every bit of every interim note is either stored at its own distinct
    address below m, or reset. No address is used twice. -/
theorem place {w m i j : ℕ} (k : Fin w) :
    (k.val < save w m j ↔ j*w+k.val < m) ∧
    (∀ h : Fin w, i < j → i*w+h.val < j*w+k.val) := by
  constructor
  · unfold save free; omega
  · intro h ij
    have e := Nat.mul_le_mul_right w ij
    rw [Nat.succ_mul] at e
    omega

example : (save 2 3 1, pay 2 3 1) = (1,1) := by decide

#print axioms amounts
#print axioms total
#print axioms enough
#print axioms place
end NoteRoom
