import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/- Rows 90 and 91. Allow arbitrary real probabilities and arbitrary
   fields, including the full complex numbers. -/
open Finset
namespace Chairs

theorem no_entry {S : Type*} [Fintype S] [DecidableEq S] (P : S → S → ℝ)
    (Y : Finset S) (nonneg : ∀ i j, 0 ≤ P i j)
    (row : ∀ i, ∑ j, P i j = 1) (column : ∀ j, ∑ i, P i j = 1)
    (stays : ∀ i ∈ Y, ∀ j ∉ Y, P i j = 0)
    (i : S) (outside : i ∉ Y) (j : S) (inside : j ∈ Y) : P i j = 0 := by
  let sent (x : S) := ∑ y ∈ Y, P x y
  let owed (x : S) : ℝ := if x ∈ Y then 1 else 0
  have enough (x : S) (_ : x ∈ univ) : owed x ≤ sent x := by
    by_cases hx : x ∈ Y
    · have full : sent x = 1 := by
        calc
          sent x = ∑ y, P x y := sum_subset (subset_univ Y) (fun y _ hy => stays x hx y hy)
          _ = 1 := row x
      simp [owed, hx, full]
    · rw [show owed x = 0 by simp [owed, hx]]
      exact sum_nonneg fun y _ => nonneg x y
  have equal : ∑ x, owed x = ∑ x, sent x := by
    unfold sent
    rw [sum_comm (f := P)]
    simp [column, owed]
  have zero := (sum_eq_sum_iff_of_le enough).mp equal i (mem_univ _)
  rw [show owed i = 0 by simp [owed, outside]] at zero
  exact (sum_eq_zero_iff_of_nonneg (fun y _ => nonneg i y)).mp zero.symm j inside

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : V ≃ₗ[K] V) (Y : Submodule K V) [FiniteDimensional K V]
    (stays : ∀ x ∈ Y, U x ∈ Y)

include stays in
theorem back (x : V) : U x ∈ Y ↔ x ∈ Y := by
  let f : V →ₗ[K] V := U.toLinearMap
  have noKernel : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr U.injective
  have eq := LinearMap.comap_eq_sup_ker_of_disjoint
    (p := Y) (f := f) stays (by simp [noKernel])
  change x ∈ Y.comap f ↔ _
  rw [eq, noKernel, sup_bot_eq]

include stays in
theorem inverse (x : V) (h : x ∈ Y) : U.symm x ∈ Y :=
  (back U Y stays _).mp (by simpa using h)

-- A density matrix is supported in Y precisely when its whole range lies in Y.
include stays in
theorem support (ρ : V →ₗ[K] V) :
    (∀ x, U (ρ (U.symm x)) ∈ Y) ↔ ∀ x, ρ x ∈ Y := by
  constructor
  · intro h x
    have r := (back U Y stays _).mp (h (U x))
    simpa using r
  · exact fun h x => stays _ (h _)

#print axioms no_entry
#print axioms back
#print axioms inverse
#print axioms support
end Chairs
