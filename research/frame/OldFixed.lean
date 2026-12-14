import OldEnd

/- Apply the numerical decay estimate to every final quantum test,
   with the first and last common steps accounted for separately. -/
noncomputable section
open Finset OldRate AgeLayout AgeTest
namespace OldFixed

theorem exact_tail : tail (9/10) 7 = OneRow.tailWeight := by
  have a : Ages.badFirst = 5995146047368 := by decide +kernel
  rw [OneRow.tailWeight,a]
  norm_num [tail,atom,AgeRisk.prob,sum_range_succ,Nat.choose]

theorem all_tests (c : Bool × Bool) (cs : List (Bool × Bool)) (z : Port 15 0)
    (size : (OldEnd.seq (c::cs) z).length = 13000000) (h j : ℕ → Port 15 0)
    {E : OldEnd.Device 15 0} (ok : effect E) :
    ∃ u v, OldEnd.reads (9/10) h (OldEnd.seq (c::cs) z) E u ∧
      OldEnd.reads (9/10) j (OldEnd.seq (c::cs) z) E v ∧ |u-v| < 9/1000 := by
  obtain ⟨u,v,a,b,t⟩ := OldEnd.ceiling (q := 9/10) (m := 7) (by norm_num)
    (by norm_num) c cs z h j ok
  simp only [OldEnd.seq,List.length_append,List.length_map,List.length_cons,List.length_nil] at size
  rw [show cs.length=12999998 by omega,exact_tail] at t
  exact ⟨u,v,a,b,t.trans_lt OneRow.thirteen⟩

#print axioms exact_tail
#print axioms all_tests
end OldFixed
