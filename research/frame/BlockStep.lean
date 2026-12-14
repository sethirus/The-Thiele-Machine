import BlockEnergy

/- Put both comparisons into one implication. In particular the old
   estimate must apply to C even if C is neither positive nor Hermitian. -/
noncomputable section
open Matrix BlockEntropy BlockEnergy
open scoped ComplexOrder MatrixOrder
namespace BlockStep
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ
local notation "Small" => Matrix Bool Bool ℂ

omit [DecidableEq n] [Fintype n] in
lemma blocks {X : Big} (h : X.PosSemidef) :
    ∃ A B C : Mat, X = fromBlocks A C Cᴴ B := by
  refine ⟨X.toBlocks₁₁, X.toBlocks₂₂, X.toBlocks₁₂, ?_⟩
  have e : X.toBlocks₁₂ᴴ = X.toBlocks₂₁ := by
    ext i j
    exact h.isHermitian.apply (Sum.inr i) (Sum.inl j)
  rw [e, fromBlocks_toBlocks]

omit [DecidableEq n] [Fintype n] in
lemma lift_star (L : Mat → Mat) (starL : ∀ X, L Xᴴ = (L X)ᴴ) (X : Big) :
    lift L Xᴴ = (lift L X)ᴴ := by
  rw [← fromBlocks_toBlocks X]
  simp [lift, old, CornerGain.both, fromBlocks_conjTranspose, starL]

theorem step [Nonempty n] {d : ℝ} (hd : 0 < d) (L : Mat → Mat)
    (starL : ∀ X, L Xᴴ = (L X)ᴴ)
    (previous : ∀ X, H d X ≤ 2 * E d L X)
    (wire : ∀ M : Small, H 2 M ≤ 2 * E 2 bit M)
    {X : Big} (h : X.PosSemidef) :
    H (2*d) X ≤ 2 * E (2*d) (lift L) X := by
  obtain ⟨A,B,C,rfl⟩ := blocks h
  exact BlockGain.induction_step (previous A) (previous B) (previous C) (wire (small d A B C))
    (BlockEntropy.inequality hd h) (BlockEnergy.inequality hd L starL A B C)

end BlockStep
#print axioms BlockStep.blocks
#print axioms BlockStep.lift_star
#print axioms BlockStep.step
