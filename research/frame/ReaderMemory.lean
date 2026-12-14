import CardExact
import WidthLaw

/- Exact alarm criterion. Taking the same time, noise, margin and
   width, feasibility implies a memory protocol with counted resets. -/
noncomputable section
open Majority Finset Real DropLast MaskCap CardExact
namespace ReaderMemory
variable {n l t : ℕ} {i : Option (Fin n)} {p : Prob} {δ : ℝ}

theorem iff_card (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i) :
    WidthLaw.bell p δ t n ↔ (t:ℝ)*Majority.failure p l ≤ 1/2-δ := by
  constructor
  · rintro ⟨a,w,b⟩
    have q (j : ℕ) (hj : j ∈ range t) :
        Majority.failure p l ≤ Alarm.falseAlarm p (a j) :=
      CardExact.minimum hp lt h _ (w j (mem_range.mp hj))
    simpa only [sum_const,card_range,nsmul_eq_mul] using (sum_le_sum q).trans b
  · intro bound
    refine ⟨fun _ => CardExact.card h,fun _ _ => rfl, ?_⟩
    have e : Alarm.falseAlarm p (CardExact.card h) = Majority.failure p l := CardExact.ring h p
    simp only [Alarm.errors,e,sum_const,card_range,nsmul_eq_mul]
    exact bound

theorem supply (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i)
    (time : 0 < t) (ok : WidthLaw.bell p δ t n) :
    RefillRun.can p n ((t-1)*(l-1)) t (1/2+δ) := by
  have allow := (iff_card hp lt h).mp ok
  have live : l ≤ n := (Nat.le_add_right l _).trans_eq h.2.symm
  have pos := h.1.pos
  have e : 1+t*(l-1) ≤ n+(t-1)*(l-1) := by
    rw [Nat.sub_mul,one_mul]
    have u := Nat.mul_le_mul_right (l-1) (show 1 ≤ t from time)
    rw [one_mul] at u
    omega
  obtain ⟨enc,C,D,b,c,paid,score⟩ := RefillRun.finite h.1 p time live e
  exact ⟨enc,C,D,b,c,paid,(by linarith only [allow] : 1/2+δ ≤ 1-(t:ℝ)*Majority.failure p l).trans score⟩

theorem transfer (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (time : 0 < t) (size : 0 < n) (ok : WidthLaw.bell p δ t n) :
    WidthLaw.pair p δ t n := by
  obtain ⟨l,i,h⟩ := chooseSlot n size
  obtain ⟨enc,C,D,_,_,_,score⟩ := supply hp lt h time ok
  exact ⟨enc,C,D,score⟩

#print axioms iff_card
#print axioms supply
#print axioms transfer
end ReaderMemory
