import WashSite

/- The extra wire splits the table into four blocks. Every earlier
   operation acts on those four blocks separately, including the two
   carrying correlations between the two values of the new wire. -/
noncomputable section
open Matrix PauliBuilt BlockEnergy CornerGain SliceGain WashSite
namespace BlockSite
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

theorem first : Site bit := by
  refine ⟨WireWeights.start, ⟨_,_,_,single_eq⟩, ?_⟩
  intro X
  ext i j
  cases i <;> cases j <;> simp [bit, tile] <;> ring

theorem extra : Site (fresh : Big → Big) := by
  refine ⟨WireWeights.extra, ⟨_,_,_,appended_eq⟩, ?_⟩
  intro X
  rw [← fromBlocks_toBlocks X]
  simp [fresh, both, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg]
  all_goals module

omit [DecidableEq n] in
lemma copies (P Q R : Mat) :
    old (three P Q R) = three (both P P) (both Q Q) (both R R) := by
  funext X
  rw [← fromBlocks_toBlocks X]
  simp [old, three, both, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg,
    fromBlocks_smul, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem inheritSite {D : Mat → Mat} (h : Site D) : Site (old D) := by
  refine ⟨WireWeights.carry h.kind, ?_, ?_⟩
  · obtain ⟨P,Q,R,e⟩ := h.threeTerms
    rw [e]
    exact ⟨_,_,_,copies P Q R⟩
  · intro X
    simp [old, h.again]

omit [Fintype n] [DecidableEq n] in
theorem independent {F : Mat → Mat} (l : Lin F) (X : Big) :
    fresh (old F X) = old F (fresh X) := by
  rw [← fromBlocks_toBlocks X]
  have neg (A : Mat) : F (-A) = -F A := by simpa using l.scale (-1) A
  simp [fresh, old, both, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg,
    l.sum, l.scale, neg]

end BlockSite
#print axioms BlockSite.first
#print axioms BlockSite.extra
#print axioms BlockSite.copies
#print axioms BlockSite.inheritSite
#print axioms BlockSite.independent
