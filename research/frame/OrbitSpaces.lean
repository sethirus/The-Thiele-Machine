import OrbitWords
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/- Every commuting family of self-adjoint translates splits the space
   into joint eigenspaces. Chosen labels are the full lists of eigenvalues.
   No basis inside a degenerate eigenspace needs to be distinguished. -/

noncomputable section
open CubeLaw Chance Module.End
namespace Slips

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem comm (x y : Bits n) : change x y = change y x := by
  funext i
  unfold change
  cases x i <;> cases y i <;> rfl

theorem assoc (x y z : Bits n) : change (change x y) z = change x (change y z) := by
  funext i
  unfold change
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem twice (x y : Bits n) : change (change x y) y = x := by
  funext i
  unfold change
  cases x i <;> cases y i <;> rfl

def relabel (m : Bits n) (f : Bits n → ℂ) (x : Bits n) := f (change x m)

theorem back (m : Bits n) (f : Bits n → ℂ) : relabel m (relabel m f) = f := by
  funext x
  rw [relabel,relabel,twice]

def image (X : Module.End ℂ E) (Z : Bits n → Module.End ℂ E) (m : Bits n) := Z m * X * Z m

def directions (X : Module.End ℂ E) (Z : Bits n → Module.End ℂ E) (f : Bits n → ℂ) :=
  ⨅ m, eigenspace (image X Z m) (f m)

variable {Z : Bits n → Module.End ℂ E}
theorem shift (X : Module.End ℂ E) (act : ∀ a b, Z a * Z b = Z (change a b))
    (x m : Bits n) :
    image X Z x * Z m = Z m * image X Z (change x m) := by
  unfold image
  rw [← mul_assoc,← mul_assoc,act m (change x m),comm m (change x m),twice,mul_assoc,act]

theorem carry {X : Module.End ℂ E} (act : ∀ a b, Z a * Z b = Z (change a b))
    (m : Bits n) {f : Bits n → ℂ} {v : E}
    (h : v ∈ directions X Z f) : Z m v ∈ directions X Z (relabel m f) := by
  simp only [directions,Submodule.mem_iInf,mem_eigenspace_iff] at h ⊢
  intro x
  rw [← Module.End.mul_apply,shift X act,Module.End.mul_apply,h,map_smul]
  rfl

theorem complete [FiniteDimensional ℂ E] {X : Module.End ℂ E}
    (self : ∀ m, (image X Z m).IsSymmetric)
    (agree : ∀ x m, x ≠ m → Commute (image X Z x) (image X Z m)) :
    ⨆ f, directions X Z f = ⊤ :=
  LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute self (fun {_ _} h => agree _ _ h)
#print axioms carry
#print axioms complete
end Slips
end

noncomputable section
open CubeLaw Chance Slips OrbitMap
namespace Drawers
variable {n : ℕ}

def Labels (f : Bits n → ℂ) := Set.range (fun m => relabel m f)

instance (f : Bits n → ℂ) : Fintype (Labels f) := by
  classical
  unfold Labels
  exact Set.fintypeRange _

theorem join (f : Bits n → ℂ) (x m : Bits n) :
    relabel (change x m) f = relabel m (relabel x f) := by
  funext i
  simp only [relabel,assoc,comm m x]

def move {f : Bits n → ℂ} (m : Bits n) (a : Labels f) : Labels f :=
  ⟨relabel m a.val, by
    obtain ⟨x,h⟩ := a.property
    exact ⟨change x m,(join f x m).trans (congrArg (relabel m) h)⟩⟩

theorem back' {f : Bits n → ℂ} (m : Bits n) (a : Labels f) : move m (move m a) = a :=
  Subtype.ext (back m a.val)

def act (f : Bits n → ℂ) : Action n (Labels f) where
  point := ⟨f,⟨fun _ => false,by funext i;apply congrArg f;funext j;simp [change]⟩⟩
  run m := ⟨move m,move m,back' m,back' m⟩
  after x m s := Subtype.ext (join s.val x m)
  reach s := by
    obtain ⟨x,h⟩ := s.property
    exact ⟨x,Subtype.ext h⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def carryBoth (X : Module.End ℂ E) {Z : Bits n → Module.End ℂ E}
    (law : ∀ a b, Z a * Z b = Z (change a b)) (rev : ∀ a, Z a * Z a = 1)
    (f : Bits n → ℂ) (m : Bits n) :
    directions X Z f ≃ₗ[ℂ] directions X Z (relabel m f) where
  toFun v := ⟨Z m v,carry law m v.property⟩
  invFun v := ⟨Z m v,by simpa only [back] using carry law m v.property⟩
  left_inv v := Subtype.ext (show Z m (Z m (v:E)) = v from by
    rw [← Module.End.mul_apply,rev];rfl)
  right_inv v := Subtype.ext (show Z m (Z m (v:E)) = v from by
    rw [← Module.End.mul_apply,rev];rfl)
  map_add' v w := Subtype.ext (map_add (Z m) (v:E) (w:E))
  map_smul' c v := Subtype.ext (map_smul (Z m) c (v:E))

theorem ranks (X : Module.End ℂ E) {Z : Bits n → Module.End ℂ E}
    (law : ∀ a b, Z a * Z b = Z (change a b)) (rev : ∀ a, Z a * Z a = 1)
    (f : Bits n → ℂ) (m : Bits n) :
    Module.finrank ℂ (directions X Z f) = Module.finrank ℂ (directions X Z (relabel m f)) :=
  (carryBoth X law rev f m).finrank_eq
#print axioms join
#print axioms back'
#print axioms act
#print axioms ranks
end Drawers
end
