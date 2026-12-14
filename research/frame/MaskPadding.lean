import MaskCount

/- Splitting a row into its two extensions cannot increase
   the amount common to two weighted lists. -/
noncomputable section
open Majority Finset MaskCap MaskCount
namespace MaskPadding

theorem one (s : ℝ) (n : ℕ) :
    common quarter s (n+1) ≤ common quarter s n := by
  let j : Fin (n+1) := 0
  let u := (univ : Word (n+1)).erase j
  have a : j ∉ u := notMem_erase _ _
  have b : u.card = n := by simp [u]
  let f (k : ℕ) := min ((3:ℝ)^(n-k)/4^n) (s/2^n)
  have small : common quarter s n = ∑ m ∈ u.powerset, f m.card := by
    rw [table,sum_powerset_apply_card,b]
    simp only [nsmul_eq_mul,f]
  rw [small,common,← Mask.all,
    show (univ : Word (n+1)) = insert j u from (insert_erase (mem_univ _)).symm,
    sum_powerset_insert a,← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have sub := mem_powerset.mp hm
  have h := card_le_card sub
  rw [b] at h
  have outside := notMem_mono sub a
  simp only [actual,uniform,card_insert_of_notMem outside,Nat.add_sub_add_right,
    show n+1-m.card = n-m.card+1 by omega]
  apply le_min
  · refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_
    rw [pow_succ,pow_succ]
    ring
  · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq ?_
    rw [pow_succ]
    ring

theorem fewer (s : ℝ) {n m : ℕ} (le : n ≤ m) :
    common quarter s m ≤ common quarter s n := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => exact (one s _).trans ih

theorem ceiling (s : ℝ) (n : ℕ) : common quarter s n ≤ 1 := by
  exact (sum_le_sum (s := univ) (fun m _ => min_le_left (weight quarter m)
    (s * weight (1/2) m))).trans_eq (Mask.total n quarter)

#print axioms one
#print axioms fewer
#print axioms ceiling
end MaskPadding
