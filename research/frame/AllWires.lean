import PauliBuilt

/- The first wire has two positions. Appending a wire gives two
   copies of every old position. The generator is a concrete function
   specified by recursion, independent of the inequality. -/
noncomputable section
open Matrix BlockEntropy BlockEnergy TwoCopies
open scoped ComplexOrder MatrixOrder
namespace AllWires

structure Box where
  pos : Type
  [finite : Fintype pos]
  [dec : DecidableEq pos]
  [occupied : Nonempty pos]
  L : Matrix pos pos ℂ → Matrix pos pos ℂ

attribute [instance] Box.finite Box.dec Box.occupied

def one : Box where
  pos := Bool
  L := bit

def more (b : Box) : Box where
  pos := b.pos ⊕ b.pos
  L := lift b.L

def box : ℕ → Box
  | 0 => one
  | k+1 => more (box k)

def valid (b : Box) (d : ℝ) :=
  Built b.L ∧ ∀ X, H d X ≤ 2 * E d b.L X

theorem start : valid one 2 :=
  ⟨PauliBuilt.single, TwoCopies.arbitrary (by norm_num) PauliBuilt.single WireBase.positive⟩

theorem next (b : Box) {d : ℝ} (hd : 0 < d) (h : valid b d) :
    valid (more b) (2*d) := by
  have b' := PauliBuilt.extend h.1
  refine ⟨b', TwoCopies.arbitrary (by positivity) b' ?_⟩
  exact fun _ v => BlockStep.step hd b.L (PauliBuilt.adjoint h.1) h.2 start.2 v

theorem dimension (k : ℕ) : Fintype.card (box k).pos = 2^(k+1) := by
  induction k with
  | zero => exact Fintype.card_bool
  | succ k ih =>
    change Fintype.card ((box k).pos ⊕ (box k).pos) = _
    rw [Fintype.card_sum, ih, pow_succ _ (k+1)]
    ring

theorem all (k : ℕ) : valid (box k) (2^(k+1)) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_comm]
    exact next (box k) (by positivity) ih

theorem entropy (k : ℕ) (X : Matrix (box k).pos (box k).pos ℂ) :
    H (Fintype.card (box k).pos) X ≤ 2 * E (Fintype.card (box k).pos) (box k).L X := by
  rw [dimension]
  push_cast
  exact (all k).2 X
end AllWires
#print axioms AllWires.start
#print axioms AllWires.next
#print axioms AllWires.dimension
#print axioms AllWires.entropy
