import AgeVotes

/- The same stored ballot appears in more than one read, while each
   new exposure to noise consumes a different random bit. -/
noncomputable section
open Finset AgeRisk AgeShift AgeVotes AgeFlips
namespace AgeSlots
variable {q : ℝ} {r d L : ℕ}

abbrev Live (d L : ℕ) :=
  {p : Fin (d+1+L) × Fin (d+1) // p.2.val ≤ p.1.val}
def slot (p : Live d L) :=
  (born d L (p.val.1.val+1) p.val.2, p.val.2)

theorem address (p : Live d L) :
    (slot p).1.val + (slot p).2.val = p.val.1.val := by
  have a := p.property
  simp only [slot,born,Nat.add_sub_cancel,Nat.mod_eq_of_lt
    (show p.val.1.val-p.val.2.val < d+1+L by omega)]
  omega

theorem distinct (d L : ℕ) : Function.Injective (@slot d L) := by
  intro p z hz
  apply Subtype.ext
  have same := congrArg Prod.snd hz
  refine Prod.ext (Fin.ext ?_) same
  rw [← address p,hz,address z]

theorem hit (u : ℕ → Board r d) (w : Tape r d L) (p : Live d L) (i : Fin r) :
    hits u w (p.val.1.val+1) p.val.2 i = w (slot p).1 i (slot p).2 := by
  have h : p.val.2.val < p.val.1.val+1 := Nat.lt_succ_of_le p.property
  simp only [hits,if_pos h,batch,atBit,dif_pos p.val.2.isLt,slot]

theorem product (q : ℝ)
    (f : Fin (d+1+L) → Fin r → Fin (d+1) → Bool → ℝ) :
    ∑ w : Tape r d L, law q w * ∏ t, ∏ i, ∏ j, f t i j (w t i j) =
      ∏ t, ∏ i, ∏ j, ∑ b, prob q b * f t i j b := by
  unfold law
  rw [independent (fun _ => weight q)
    (fun t (s : Life r (d+1)) => ∏ i, ∏ j, f t i j (s i j))]
  apply prod_congr rfl
  intro t _
  unfold weight
  rw [independent (fun _ => digit q)
    (fun i (s : Word (d+1)) => ∏ j, f t i j (s j))]
  apply prod_congr rfl
  intro i _
  exact independent (fun _ => prob q) (f t i)

#print axioms address
#print axioms distinct
#print axioms hit
#print axioms product
end AgeSlots
