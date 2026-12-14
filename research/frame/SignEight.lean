import SignedReserve

/- The two distributions are written in units with mean one.
   Both signs survive on one place each, of the original eight. -/
noncomputable section
open Real Finset
namespace SignEight

def left (i : Fin 8) : ℝ := if i.val = 0 then 4 else if i.val = 1 then 0 else 2/3
def right (i : Fin 8) : ℝ := if i.val = 1 then 4 else if i.val = 0 then 0 else 2/3
def survive (x y : Fin 8 → ℝ) (i : Fin 8) := max (x i - y i) 0
def entropy (x : Fin 8 → ℝ) := (∑ i, x i * log (x i)) / 8
def mass (x : Fin 8 → ℝ) := (∑ i, x i) / 8
def normalized (x : Fin 8 → ℝ) (i : Fin 8) := x i / mass x

theorem input : mass left = 1 ∧ mass right = 1 ∧ ∀ i, 0 ≤ left i ∧ 0 ≤ right i := by
  refine ⟨?_,?_,?_⟩
  · norm_num [mass,Fin.sum_univ_succ,Fin.val_succ,left]
  · norm_num [mass,Fin.sum_univ_succ,Fin.val_succ,right]
  · intro i; unfold left right; split_ifs <;> norm_num

theorem difference : mass (survive left right) = 1/2 ∧ mass (survive right left) = 1/2 := by
  norm_num [mass,Fin.sum_univ_succ,Fin.val_succ,survive,left,right]

theorem fails :
    entropy left + 1/2 < mass (survive left right) * entropy (normalized (survive left right)) ∧
    entropy right + 1/2 < mass (survive right left) * entropy (normalized (survive right left)) := by
  simp only [entropy,normalized,difference.1,difference.2]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,survive,left,right]
  linarith only [SignedReserve.correction]

end SignEight
#print axioms SignEight.input
#print axioms SignEight.difference
#print axioms SignEight.fails
