import RefillRun

/- Pair a losing mask with its winning complement. The note is the
   same. Only the input bit is exchanged, even with a reference. -/
noncomputable section
open scoped Matrix MatrixMap
open Majority Vote Finset Bank Move Round SealedMemory Guarantee NextVote
namespace Exchange
variable {l m : ℕ}

def toggle (x : Bit) : Bit := bit.symm (!(bit x))

theorem twice (x : Bit) : toggle (toggle x) = x := by simp [toggle]
def exchange := iso _ (picked (Function.LeftInverse.injective (show
    Function.LeftInverse toggle toggle from twice)))

theorem back : exchange ∘ₘ exchange = CPTPMap.id := by
  have p : pick toggle * pick toggle = 1 := by
    ext i j
    rw [select]
    simp [pick,Matrix.one_apply,twice]
  have id : (1 : Matrix Bit Bit ℂ)ᴴ * 1 = 1 := by simp
  unfold exchange
  rw [seq _ _ id p]
  apply CPTPMap.ext
  exact MatrixMap.congruence_one_eq_id

variable (odd : Odd l)

theorem complement (d : Wire m) (s : Word l) :
    put odd d sᶜ ∘ₘ exchange = put odd d s := by
  apply seq
  have h (a : Bit) : idx odd d sᶜ (toggle a) = idx odd d s a := by
    cases u : (vote odd s).1 <;> simp [idx,toggle,paired,u]
  ext i j
  rw [select,code,code,select,select,h]

variable {u : ℕ} (Φ : ℕ → CPTPMap (Wire (l+m)) (Wire (l+m)))

theorem bad (good : passes odd Φ u) (j : ℕ) (hj : j < u) (d : Wire m)
    (ready : NoteSwap.ready (l-1) j d) (s : Word l) (lost : (vote odd s).1 = true) :
    ∃ d' : Wire m, NoteSwap.ready (l-1) (j+1) d' ∧
      Φ j ∘ₘ put odd d s = put odd d' ∅ ∘ₘ exchange := by
  obtain ⟨v,h,e⟩ := good.2 j hj d ready sᶜ (by simp [paired,lost])
  refine ⟨v,h,?_⟩
  rw [← complement odd d s, ← CPTPMap.compose_assoc, e]

theorem last (s : Word l) (d : Wire m) (lost : (vote odd s).1 = true) :
    final odd m ∘ₘ put odd d s = exchange := by
  rw [← complement odd d s, ← CPTPMap.compose_assoc, put,
    return_bit odd sᶜ d (by simp [paired,lost]),CPTPMap.id_compose]

#print axioms twice
#print axioms back
#print axioms complement
#print axioms bad
#print axioms last
end Exchange
