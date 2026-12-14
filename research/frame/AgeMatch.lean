import AgeMemory
import OldEnd
import AgeCompare

/- At the same fresh budget and the same suffix length, give the
   original construction every final test. The two-row machine
   uses extra internal room, explicitly counted below. -/
noncomputable section
open AgeLayout AgeTest
namespace AgeMatch
variable {q ε : ℝ}

def fades (q ε : ℝ) (m pad L : ℕ) :=
  ∀ (c : Bool × Bool) (cs : List (Bool × Bool)) (z : Port (2*m+1) pad),
    (OldEnd.seq (c::cs) z).length = L →
    ∀ (h j : ℕ → Port (2*m+1) pad) (E : OldEnd.Device (2*m+1) pad), effect E →
      ∃ u v, OldEnd.reads q h (OldEnd.seq (c::cs) z) E u ∧
        OldEnd.reads q j (OldEnd.seq (c::cs) z) E v ∧ |u-v| ≤ ε

theorem separation (lo : 0 < q) (hi : q < 1) (pos : 0 < ε) (cap : ε < 1) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ r pad L : ℕ, Odd r ∧ pad ≤ 1 ∧
      Fintype.card (Input r pad) = k ∧
      Fintype.card (Input r pad ⊕ Site r 1) = k+2*r ∧
      2 ≤ L ∧ AgeMemory.succeeds q ε r 1 pad L ∧
      ∀ m p : ℕ, Fintype.card (Input (2*m+1) p) ≤ k → fades q ε m p L := by
  obtain ⟨K,h⟩ := AgeCompare.budget lo hi pos cap
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨odd,room,n,sep,e⟩ := h k hk
  let r := AgeDepth.length k
  let pad := k-(r+2)
  have j : r+2+pad = k := Nat.add_sub_of_le room
  obtain ⟨f,g⟩ := AgeLayout.count r 1 pad
  rw [j] at f g
  have gap : pad ≤ 1 := by
    unfold pad r AgeDepth.length
    omega
  refine ⟨r,pad,n+2,odd,gap,f,g,by omega,AgeMemory.success lo hi sep pad,?_⟩
  intro m p count c cs z size h j E ok
  rw [(AgeLayout.count _ 0 _).1] at count
  simp only [OldEnd.seq,List.length_append,List.length_map,List.length_cons,List.length_nil] at size
  obtain ⟨u,v,a,b,t⟩ := OldEnd.ceiling lo hi c cs z h j ok
  rw [show cs.length=n by omega] at t
  exact ⟨u,v,a,b,t.trans (e m (by omega))⟩

#print axioms separation
end AgeMatch
