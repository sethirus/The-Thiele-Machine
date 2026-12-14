import Bank
noncomputable section
open Vote Bank
namespace NoteWire
variable {w m n : ℕ}

abbrev Layout (w m n : ℕ) := Bit × Wire w × Wire m ≃ Wire n

def rest (w m : ℕ) : Wire (1+w+m) ≃ Bit × Wire w × Wire m :=
  (Bank.splitAt (1+w) m).trans
    ((Equiv.prodCongr (Bank.splitAt 1 w) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def join (w m : ℕ) (i : Fin (w+1)) :
    (Bit × Wire w × Wire m) × Bool ≃ Bit × Wire (w+1) × Wire m where
  toFun a := (a.1.1, Fin.insertNth (α := fun _ => Bool) i a.2 a.1.2.1, a.1.2.2)
  invFun b := ((b.1, Fin.removeNth (α := fun _ => Bool) i b.2.1, b.2.2), b.2.1 i)
  left_inv := by rintro ⟨⟨b,a,d⟩,c⟩; simp
  right_inv := by rintro ⟨b,a,d⟩; simp

def addr (L : Layout w m n) (a : Wire w) (d : Wire m) (x : Bit) := L (x,a,d)

theorem one (L : Layout w m n) (i : Fin w) :
    ∃ e : Wire (1+(w-1)+m) × Bool ≃ Wire n, ∀ a : Wire w, ∀ d : Wire m,
      ∃ f : Bit → Wire (1+(w-1)+m),
        (∀ x, addr L a d x = e (f x, a i)) ∧
        ∀ x, addr L (Function.update a i false) d x = e (f x,false) := by
  cases w with
  | zero => exact Fin.elim0 i
  | succ w =>
    rw [Nat.succ_sub_one]
    refine ⟨(Equiv.prodCongr (rest w m) (Equiv.refl _)).trans
      ((join w m i).trans L), ?_⟩
    intro a d
    refine ⟨fun x => (rest w m).symm
      (x,Fin.removeNth (α := fun _ => Bool) i a,d), ?_, ?_⟩ <;>
      intro x <;> simp [addr, join]

#print axioms one
end NoteWire
