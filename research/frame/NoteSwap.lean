import NoteRoom
import Vote

/- The current note is a binary string. Swap every bit with the
   reserved blank at its own address if present, then clear the
   remaining suffix by one-wire resets. -/
open NoteRoom Vote
namespace NoteSwap
variable {w m : ℕ}

def exchange (j : ℕ) (b : Wire w × Wire m) : Wire w × Wire m :=
  (fun k => if h : j*w+k.val < m then b.2 ⟨j*w+k.val,h⟩ else b.1 k,
   fun i => if h : j*w ≤ i.val ∧ i.val-j*w < w then b.1 ⟨i.val-j*w,h.2⟩ else b.2 i)

theorem twice (j : ℕ) : Function.Involutive (exchange (w := w) (m := m) j) := by
  intro b
  apply Prod.ext <;> funext k <;> simp only [exchange]
  · split
    · rw [dif_pos (by omega)]
      apply congrArg b.1
      apply Fin.ext
      simp
    · rfl
  · split
    · rw [dif_pos (by omega)]
      apply congrArg b.2
      apply Fin.ext
      dsimp
      omega
    · rfl

def ready (w j : ℕ) (d : Wire m) := ∀ i : Fin m, j*w ≤ i.val → d i = false

theorem after (j : ℕ) (a : Wire w) (d : Wire m) (h : ready w j d) :
    ready w (j+1) (exchange j (a,d)).2 ∧
    ∀ k : Fin w, k.val < save w m j → (exchange j (a,d)).1 k = false := by
  constructor
  · intro i hi
    rw [Nat.succ_mul] at hi
    simp only [exchange, dif_neg (show ¬ (j*w ≤ i.val ∧ i.val-j*w < w) by omega)]
    apply h
    omega
  · intro k hk
    have e := (place (i := j) (j := j) (m := m) k).1.mp hk
    simp only [exchange,dif_pos e]
    apply h
    simp

/-- A diagram of single-bit replacements, including the empty suffix. -/
inductive Erase : Wire w → Wire w → ℕ → Prop where
  | none (a) : Erase a a 0
  | next {a b i} (e : Erase a b i) (k : Fin w) :
      Erase a (Function.update b k false) (i+1)

theorem suffix (a : Wire w) (r : ℕ) (h : r ≤ w)
    (zeros : ∀ k : Fin w, k.val < w-r → a k = false) :
    Erase a (fun _ => false) r := by
  have fill (i : ℕ) (hi : i ≤ r) :
      ∃ b, Erase a b i ∧ ∀ k : Fin w, k.val < w-r+i → b k = false := by
    induction i with
    | zero => exact ⟨a, .none a, zeros⟩
    | succ i ih =>
      obtain ⟨b,e,z⟩ := ih (by omega)
      let q : Fin w := ⟨w-r+i,by omega⟩
      refine ⟨_, .next e q, ?_⟩
      intro k hk
      by_cases eq : k = q
      · rw [eq, Function.update_self]
      · rw [Function.update_of_ne eq]
        have ne : k.val ≠ w-r+i := fun h => eq (Fin.ext h)
        apply z
        omega
  obtain ⟨b,e,z⟩ := fill r le_rfl
  have same : b = fun _ => false := funext fun k => z k (by omega)
  exact same ▸ e

theorem renew (j : ℕ) (a : Wire w) (d : Wire m) (h : ready w j d) :
    ready w (j+1) (exchange j (a,d)).2 ∧
    Erase (exchange j (a,d)).1 (fun _ => false) (pay w m j) := by
  obtain ⟨next,zero⟩ := after j a d h
  have sum := (amounts w m j).1
  refine ⟨next,suffix _ _ (by omega) ?_⟩
  intro k hk
  exact zero k (by omega)

#print axioms twice
#print axioms after
#print axioms suffix
#print axioms renew
end NoteSwap
