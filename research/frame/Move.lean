import Bank

/- With a change of basis we can swap any two note positions.
   The final decoder may discard the notes. No controller does. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap
open Majority Vote Finset Bank
namespace Move
variable {l m : ℕ}

theorem seq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {X : Matrix B A ℂ} {Y : Matrix C B ℂ} {Z : Matrix C A ℂ}
    (x : Xᴴ * X = 1) (y : Yᴴ * Y = 1) (z : Zᴴ * Z = 1) (e : Y*X = Z) :
    iso Y y ∘ₘ iso X x = iso Z z := by
  subst Z
  apply CPTPMap.ext
  apply LinearMap.ext
  intro a
  change Y * (X * a * Xᴴ) * Yᴴ = Y * X * a * (Y * X)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

def perm (π : Equiv.Perm (Slot l m)) : Equiv.Perm (Bit × Slot l m) :=
  Equiv.prodCongr (Equiv.refl Bit) π

def unit (odd : Odd l) (π : Equiv.Perm (Slot l m)) :=
  frame odd m * pick (perm π) * (frame odd m)ᴴ

theorem reversible (odd : Odd l) (π : Equiv.Perm (Slot l m)) :
    (unit odd π)ᴴ * unit odd π = 1 := by
  refine Bank.compose _ _ ?_ ?_
  · exact Bank.compose _ _ (gram odd m) (picked (perm π).injective)
  · rw [Matrix.conjTranspose_conjTranspose, full]

def control (odd : Odd l) (π : Equiv.Perm (Slot l m)) :=
  iso _ (reversible odd π)

theorem unitary (odd : Odd l) (π : Equiv.Perm (Slot l m)) :
    (control odd π).IsUnitary := by
  have h := reversible odd π
  exact ⟨⟨unit odd π, h, mul_eq_one_comm.mp h⟩, rfl⟩

theorem unital (odd : Odd l) (π : Equiv.Perm (Slot l m)) :
    (control odd π).map 1 = 1 := by
  change unit odd π * 1 * (unit odd π)ᴴ = 1
  rw [Matrix.mul_one]
  exact mul_eq_one_comm.mp (reversible odd π)

def blank (odd : Odd l) := (vote odd ∅).2

theorem empty (odd : Odd l) : (vote odd ∅).1 = false := by
  have h : ¬ (vote odd ∅).1 = true := by rw [wrong]; simp
  simpa using h

theorem renew (odd : Odd l) (π : Equiv.Perm (Slot l m)) {s : Word l} {d d' : Wire m}
    (good : (vote odd s).1 = false) (shift : π ((vote odd s).2, d) = (blank odd, d')) :
    control odd π ∘ₘ iso _ (fits odd d s) = iso _ (fits odd d' ∅) := by
  apply seq
  rw [unit, code, code, Matrix.mul_assoc, ← Matrix.mul_assoc (frame odd m)ᴴ, gram, Matrix.one_mul]
  ext i j
  rw [select, select, select]
  have h : perm π (idx odd d s j) = idx odd d' ∅ j := by
    simp only [perm, idx, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, good, empty, shift, blank]
  rw [h]

def unpack (odd : Odd l) (m : ℕ) : CPTPMap (Wire (l+m)) (Bit × Slot l m) :=
  iso (frame odd m)ᴴ (by rw [Matrix.conjTranspose_conjTranspose, full])

def final (odd : Odd l) (m : ℕ) : CPTPMap (Wire (l+m)) Bit :=
  CPTPMap.traceRight ∘ₘ unpack odd m

theorem drop {A D : Type*} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D] (d : D) :
    CPTPMap.traceRight ∘ₘ iso _ (picked (show Function.Injective (fun a : A => (a,d)) from
      fun _ _ h => congrArg Prod.fst h)) = CPTPMap.id := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  let K := pick (fun a : A => (a,d))
  change Matrix.traceRight (K * X * Kᴴ) = X
  ext i j
  simp [Matrix.traceRight, Matrix.mul_apply, K, pick, ite_mul, mul_ite, ite_and,
    apply_ite (star : ℂ → ℂ)]

theorem return_bit (odd : Odd l) (s : Word l) (d : Wire m)
    (good : (vote odd s).1 = false) :
    final odd m ∘ₘ iso _ (fits odd d s) = CPTPMap.id := by
  have h : unpack odd m ∘ₘ iso _ (fits odd d s) =
      iso _ (picked (inj odd d s)) := by
    apply seq
    rw [code, ← Matrix.mul_assoc, gram, Matrix.one_mul]
  have f : idx odd d s = fun a => (a, (vote odd s).2, d) := by
    funext a
    simp [idx, good]
  unfold final
  rw [CPTPMap.compose_assoc, h]
  convert drop (A := Bit) ((vote odd s).2, d) using 2
  all_goals simp [f]

#print axioms seq
#print axioms reversible
#print axioms unitary
#print axioms unital
#print axioms renew
#print axioms drop
#print axioms return_bit
end Move
