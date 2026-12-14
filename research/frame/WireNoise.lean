import WashProduct
import BlockSite

/- Multiply the actual wire factors. The recursive case acts on every
   block using all earlier wires, then washes the new wire once. -/
noncomputable section
open Matrix WashSite WashProduct BlockEnergy AllWires
namespace WireNoise
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

lemma inheritProduct {L : Mat → Mat} {N : ℝ → Mat → Mat} (p : Product L N) :
    Product (old L) (fun q => old (N q)) := by
  induction p with
  | empty =>
    have z : old (fun _ : Mat => 0) = fun _ => 0 := by funext X; simp [old]
    have i : old (fun X : Mat => X) = fun X => X := by funext X; exact fromBlocks_toBlocks X
    simp only [z, i]
    exact .empty
  | @append L N D _ d c ih =>
    have s : old (fun X => L X + D X) = fun X => old L X + old D X := by
      funext X
      simp [old, fromBlocks_add]
    have e (q : ℝ) : old (extend N D q) = extend (fun r => old (N r)) (old D) q := by
      funext X
      simp [old, extend, wash, fromBlocks_smul, fromBlocks_add]
    simp only [s,e]
    exact Product.append ih (BlockSite.inheritSite d) (by intros; simp [old, c])

theorem addWire {L : Mat → Mat} {N : ℝ → Mat → Mat} (p : Product L N) :
    Product (lift L) (extend (fun r => old (N r)) PauliBuilt.fresh) :=
  Product.append (inheritProduct p) BlockSite.extra
    (fun q => BlockSite.independent ((laws p).2 q))

abbrev Table (k : ℕ) := Matrix (box k).pos (box k).pos ℂ

def noise : (k : ℕ) → ℝ → Table k → Table k
  | 0 => wash bit
  | k+1 => extend (fun r => old (noise k r)) PauliBuilt.fresh

theorem actual (k : ℕ) : Product (box k).L (noise k) := by
  induction k with
  | zero =>
    have h := Product.append Product.empty BlockSite.first (fun _ _ => rfl)
    simp only [zero_add] at h
    exact h
  | succ k ih => exact addWire ih

end WireNoise
#print axioms WireNoise.inheritProduct
#print axioms WireNoise.addWire
#print axioms WireNoise.actual
