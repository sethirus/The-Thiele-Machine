import OneReset
import NoteWire
import NextVote

/- A single schedule for every possible note. A reset never reads
   either the protected input or the outcome of a vote. -/
noncomputable section
open scoped Matrix MatrixMap
open Bank PairTest Delivery NoteWire SealedMemory
namespace ClearNote
variable {w m n : ℕ} {x y z : Joint n} {r s : ℕ}

theorem followed (a : Work x y r) (b : Work y z s) : Work x z (r+s) := by
  induction b with
  | idle => exact a
  | keep _ c u ih => exact Work.keep ih c u
  | wipe _ e zero eq ih => exact Work.wipe ih e zero eq

/-- One circuit, chosen independently of the state on which it runs.
    The unital channels and the address of each reset are fixed. -/
inductive cost : CPTPMap (Wire n) (Wire n) → ℕ → Prop where
  | keep {C : CPTPMap (Wire n) (Wire n)} (u : C.map 1 = 1) : cost C 0
  | wipe {k : ℕ} (e : Wire k × Bool ≃ Wire n) : cost (OneReset.channel e) 1
  | combine {C D : CPTPMap (Wire n) (Wire n)} {r s : ℕ} (a : cost C r) (b : cost D s) :
      cost (D ∘ₘ C) (r+s)

theorem realizes {C : CPTPMap (Wire n) (Wire n)} (a : cost C r) (ρ : Joint n) :
    Work ρ (((CPTPMap.id (dIn := Safe)).prod C) ρ) r := by
  induction a generalizing ρ with
  | keep u => exact Work.keep (.idle ρ) _ u
  | wipe e => exact OneReset.wipe e ρ
  | combine _ _ ih jh =>
    rw [SealedMemory.prod_comp, CPTPMap.compose_eq]
    exact followed (ih ρ) (jh _)

theorem idle : cost (CPTPMap.id (dIn := Wire n)) 0 := .keep rfl

theorem addr_inj (L : Layout w m n) (a : Wire w) (d : Wire m) :
    Function.Injective (addr L a d) := fun _ _ h => congrArg Prod.fst (L.injective h)

def stored (L : Layout w m n) (a : Wire w) (d : Wire m) :=
  iso _ (picked (addr_inj L a d))

theorem scrub (L : Layout w m n) (r : ℕ) (h : r ≤ w) :
    ∃ C : CPTPMap (Wire n) (Wire n), cost C r ∧
      ∀ (a : Wire w) (d : Wire m), (∀ i : Fin w, i.val < w-r → a i = false) →
        C ∘ₘ stored L a d = stored L (fun _ => false) d := by
  induction r with
  | zero =>
    refine ⟨_, idle, ?_⟩
    intro a d clear
    have zero : a = fun _ => false := funext fun i => clear i (by omega)
    rw [zero,CPTPMap.id_compose]
  | succ r ih =>
    obtain ⟨C,c,f⟩ := ih (by omega)
    let i : Fin w := ⟨w-(r+1),by omega⟩
    obtain ⟨e,split⟩ := NoteWire.one L i
    refine ⟨C ∘ₘ OneReset.channel e, ?_, ?_⟩
    · rw [Nat.add_comm r 1]
      exact cost.combine (.wipe e) c
    intro a d clear
    obtain ⟨u,old,new⟩ := split a d
    have erase : OneReset.channel e ∘ₘ stored L a d =
        stored L (Function.update a i false) d :=
      OneReset.onCode e (addr_inj L a d) (addr_inj L (Function.update a i false) d) (a i) u old new
    rw [CPTPMap.compose_assoc,erase]
    apply f
    intro j hj
    by_cases eq : j = i
    · rw [eq,Function.update_self]
    · rw [Function.update_of_ne eq]
      have ne : j.val ≠ w-(r+1) := fun h => eq (Fin.ext h)
      apply clear
      omega

#print axioms followed
#print axioms realizes
#print axioms idle
#print axioms addr_inj
#print axioms scrub
end ClearNote
