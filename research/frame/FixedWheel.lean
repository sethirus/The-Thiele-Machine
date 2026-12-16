import DeskForever

/- A finite test for a *specified* wheel. It certifies the very same
   wiring even after the test horizon. -/
open Finset OutsideRoom
namespace FixedWheel
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def cutoff (W : ℕ) := Fintype.card S * W - D.card + 1

theorem lasting {W : ℕ} {F : I → Wire S}
    (h : Works D f k W (cutoff D W) F) : ∀ T, Works D f k W T F := by
  let H := cutoff D W
  have flat : ∃ t < H, seen D F (t+1) = seen D F t := by
    by_contra! bad
    have many (i) (hi : i ≤ H) : D.card + i ≤ (seen D F i).card := by
      induction i with
      | zero => simp [seen]
      | succ i ih =>
        have sub : seen D F i ⊆ seen D F (i+1) := by
          rw [seen]; exact subset_union_left
        have more := card_lt_card (show seen D F i ⊂ seen D F (i+1) from
          ⟨sub, fun rev => bad i hi (Subset.antisymm rev sub)⟩)
        have := ih (Nat.le_of_succ_le hi)
        omega
    have big := many H le_rfl
    have small := card_le_card (stay D f k h H)
    simp only [board, card_product, card_univ, card_range] at small
    unfold H cutoff at *
    omega
  obtain ⟨t, ht, eq⟩ := flat
  have mono : Monotone (seen D F) := monotone_nat_of_le_succ fun i => by
    rw [seen]; exact subset_union_left
  have sub (i) : seen D F i ⊆ seen D F t := by
    induction i with
    | zero => exact mono (Nat.zero_le t)
    | succ i ih =>
      rw [seen]
      apply union_subset ih
      intro p hp
      obtain ⟨a,ha,hit⟩ := mem_biUnion.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hit
      rw [← eq, seen]
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ (ih hq)⟩)
  exact fun _ => ⟨h.blank,h.separate,h.inside,fun i _ p hp => h.correct t ht p (sub i hp)⟩

theorem test (pos : ∀ a, 0 < k a) (starts : D.Nonempty) (W : ℕ) :
    (∃ F, ∀ T, Works D f k W T F) ↔ ∀ s, need D f k (cutoff D W) s ≤ W := by
  rw [← exact_room D f k pos starts]
  exact ⟨fun ⟨F,h⟩ => ⟨F,h _⟩, fun ⟨F,h⟩ => ⟨F,lasting D f k h⟩⟩

#print axioms lasting
#print axioms test
end FixedWheel
