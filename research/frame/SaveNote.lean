import ClearNote

/- The unitary on the voting block and its spare wires is fixed
   before the first vote. The spare address changes with the day. -/
noncomputable section
open scoped Matrix MatrixMap
open Vote Majority Bank Move NoteWire ClearNote Round
namespace SaveNote
variable {l m : ℕ}

def digits (odd : Odd l) : Note l ≃ Wire (l-1) :=
  Fintype.equivOfCardEq (by
    obtain ⟨k,rfl⟩ := odd
    rw [notes, Nat.add_sub_cancel]
    simp [Wire])

def label (odd : Odd l) : Note l ≃ Wire (l-1) :=
  (digits odd).trans (Equiv.swap (digits odd (blank odd)) (fun _ => false))

variable (odd : Odd l)
theorem zero : label odd (blank odd) = fun _ => false := by simp [label]

def board (odd : Odd l) (m : ℕ) : Layout (l-1) m (l+m) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (label odd).symm (Equiv.refl _))).trans
    (dimension odd m)

def route (odd : Odd l) (m j : ℕ) : Bit × Slot l m ≃ Wire (l+m) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (label odd) (Equiv.refl _)).trans
      (NoteSwap.twice j).toPerm)).trans (board odd m)

def openBox (odd : Odd l) (m j : ℕ) :=
  pick (route odd m j) * (frame odd m)ᴴ

theorem basis (m j : ℕ) : (openBox odd m j)ᴴ * openBox odd m j = 1 :=
  Bank.compose _ _ (picked (route odd m j).injective)
    (by rw [Matrix.conjTranspose_conjTranspose, full])

def read (odd : Odd l) (m j : ℕ) := iso _ (basis odd m j)

def closeBox (odd : Odd l) (m : ℕ) := frame odd m * (pick (dimension odd m))ᴴ

theorem closing (m : ℕ) : (closeBox odd m)ᴴ * closeBox odd m = 1 := by
  apply Bank.compose _ _ (gram odd m)
  rw [Matrix.conjTranspose_conjTranspose]
  exact (Matrix.mul_eq_one_comm_of_equiv (dimension odd m)).mp (picked (dimension odd m).injective)

def pack (odd : Odd l) (m : ℕ) := iso _ (closing odd m)

theorem free {n : ℕ} (X : Matrix (Wire n) (Wire n) ℂ) (h : Xᴴ * X = 1) :
    cost (iso _ h) 0 := by
  apply cost.keep
  change X * 1 * Xᴴ = 1
  rw [Matrix.mul_one]
  exact mul_eq_one_comm.mp h

theorem cleanIdx (s : Word l) (d : Wire m) (x : Bit) (good : (vote odd s).1 = false) :
    idx odd d s x = (x,(vote odd s).2,d) := by simp [idx,good]

theorem opened (j : ℕ) (s : Word l) (d : Wire m) (good : (vote odd s).1 = false) :
    let b := NoteSwap.exchange j (label odd (vote odd s).2,d)
    read odd m j ∘ₘ put odd d s = stored (board odd m) b.1 b.2 := by
  apply seq
  rw [openBox, code, Matrix.mul_assoc, ← Matrix.mul_assoc (frame odd m)ᴴ, gram, Matrix.one_mul]
  ext i x
  rw [select, cleanIdx odd s d x good]
  rfl

theorem packed (d : Wire m) :
    pack odd m ∘ₘ stored (board odd m) (fun _ => false) d = put odd d ∅ := by
  apply seq
  have h : pick (addr (board odd m) (fun _ => false) d) =
      pick (dimension odd m) * pick (idx odd d ∅) := by
    ext i x
    rw [select, cleanIdx odd ∅ d x (empty odd)]
    have t : addr (board odd m) (fun _ => false) d x = dimension odd m (x,(vote odd ∅).2,d) := by
      change dimension odd m (x,(label odd).symm (fun _ => false),d) = _
      rw [← zero odd, Equiv.symm_apply_apply]
      rfl
    simp only [pick, Matrix.of_apply, t]
  rw [h, closeBox, Matrix.mul_assoc, ← Matrix.mul_assoc (pick (dimension odd m))ᴴ,
    picked (dimension odd m).injective, Matrix.one_mul]
  rfl

theorem turn (m j : ℕ) :
    ∃ C : CPTPMap (Wire (l+m)) (Wire (l+m)), cost C (NoteRoom.pay (l-1) m j) ∧
    ∀ d : Wire m, NoteSwap.ready (l-1) j d →
    ∀ s : Word l, (vote odd s).1 = false →
      ∃ d' : Wire m, NoteSwap.ready (l-1) (j+1) d' ∧ C ∘ₘ put odd d s = put odd d' ∅ := by
  have sum := (NoteRoom.amounts (l-1) m j).1
  obtain ⟨S,c,erase⟩ := scrub (board odd m) (NoteRoom.pay (l-1) m j) (by omega)
  refine ⟨pack odd m ∘ₘ (S ∘ₘ read odd m j), ?_, ?_⟩
  · simpa only [Nat.zero_add,Nat.add_zero] using
      cost.combine (cost.combine (free _ (basis odd m j)) c) (free _ (closing odd m))
  intro d ready s good
  obtain ⟨next,z⟩ := NoteSwap.after j (label odd (vote odd s).2) d ready
  refine ⟨_,next,?_⟩
  rw [CPTPMap.compose_assoc,CPTPMap.compose_assoc,opened odd j s d good,
    erase _ _ (fun i h => z i (by omega)),packed]

#print axioms zero
#print axioms basis
#print axioms closing
#print axioms free
#print axioms cleanIdx
#print axioms opened
#print axioms packed
#print axioms turn
end SaveNote
