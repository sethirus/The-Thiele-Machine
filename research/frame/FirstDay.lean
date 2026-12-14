import ReaderMemory
import MaskBlock

/- With one noise layer, the best possible Bell score and the
   least false alarm probability add up to one. -/
noncomputable section
open Majority PairTest FairWidth DropLast MaskCap Joined CardExact
namespace FirstDay
variable {n l : ℕ} {i : Option (Fin n)} {p : Prob} {δ : ℝ}

theorem ceiling (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i)
    (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (D : CPTPMap (Wire n) Safe) :
    readout p Φ (start enc) D 1 ≤ 1 - Majority.failure p l := by
  have c := MaskBlock.one (j := 0) p Φ (start enc)
    (show 0 ≤ scale p n from (Real.exp_pos _).le) (MaskBlock.capped _)
  have e := MaskBlock.result p Φ (start enc) c D
  rw [← CardExact.priceTag hp lt h]
  exact e.trans (by linarith)

theorem attained (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i) :
    RefillRun.can p n 0 1 (1-Majority.failure p l) := by
  obtain ⟨enc,C,D,b,c,paid,score⟩ := ReaderMemory.supply (δ := 1/2-Majority.failure p l)
    hp lt h (show 0 < 1 from by decide) ((ReaderMemory.iff_card hp lt h).mpr (by simp))
  exact ⟨enc,C,D,b,c,(by simpa using paid),(by linarith : 1-Majority.failure p l ≤ 1/2+(1/2-Majority.failure p l)).trans score⟩

theorem iff_one (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (size : 0 < n) :
    WidthLaw.bell p δ 1 n ↔ WidthLaw.pair p δ 1 n := by
  refine ⟨ReaderMemory.transfer hp lt (by decide) size, ?_⟩
  rintro ⟨enc,Φ,D,score⟩
  obtain ⟨l,i,h⟩ := chooseSlot n size
  apply (ReaderMemory.iff_card hp lt h).mpr
  norm_num
  linarith [ceiling hp lt h enc Φ D]

#print axioms ceiling
#print axioms attained
#print axioms iff_one
end FirstDay
