import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Basic

open Finset
namespace Spread

-- Each finish has capacity one. Any set carrying all the mass of D
-- has at least as many places as D, even when the step is stochastic.
theorem room {S : Type*} [Fintype S] (P : S → S → ℝ)
    (nonneg : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = 1)
    (column : ∀ j, ∑ i, P i j = 1) (D Y : Finset S)
    (lands : ∀ i ∈ D, ∀ j ∉ Y, P i j = 0) :
    D.card ≤ Y.card := by
  classical
  have all (i) (hi : i ∈ D) : ∑ j ∈ Y, P i j = 1 :=
    (sum_subset (subset_univ Y) (fun j _ hj => lands i hi j hj)).trans (row i)
  have cap (j) : ∑ i ∈ D, P i j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _ => nonneg i j)).trans_eq (column j)
  have count : (D.card : ℝ) ≤ Y.card := by
    calc
      _ = ∑ i ∈ D, ∑ j ∈ Y, P i j := by rw [sum_congr rfl all]; simp
      _ = ∑ j ∈ Y, ∑ i ∈ D, P i j := sum_comm
      _ ≤ ∑ _j ∈ Y, (1 : ℝ) := sum_le_sum (fun j _ => cap j)
      _ = _ := by simp
  exact Nat.cast_le.mp count

theorem two {S : Type*} [Fintype S] (P : S → S → ℝ)
    (nonneg : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = 1)
    (column : ∀ j, ∑ i, P i j = 1) (A B Y : Finset S)
    (apart : Disjoint A B) (same : A.card = B.card)
    (lands : ∀ i, i ∈ A ∨ i ∈ B → ∀ j ∉ Y, P i j = 0) :
    2 * A.card ≤ Y.card := by
  classical
  have h := room P nonneg row column (A ∪ B) Y (fun i hi => lands i (mem_union.mp hi))
  rw [card_union_of_disjoint apart, ← same, ← two_mul] at h
  exact h

-- More generally even an infinite set of joint starts embeds in the outside.
theorem outside {M O : Type*} (G : M × O → M × O) (inj : Function.Injective G)
    (J : Set (M × O)) (m : M) (same : ∀ x ∈ J, (G x).1 = m) :
    Set.InjOn (fun x => (G x).2) J :=
  fun x hx y hy eq => inj (Prod.ext ((same x hx).trans (same y hy).symm) eq)

abbrev Dot := Option Bool

def wrap (b : Bool) (x : Dot × List Dot) : Dot × List Dot :=
  (some (x.1.getD b), x.1 :: x.2)

theorem missing (b : Bool) :
    Countable (Dot × List Dot) ∧ Function.Injective (wrap b) ∧
    ¬ Function.Surjective (wrap b) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro ⟨x, xs⟩ ⟨y, ys⟩ eq
    simpa [wrap] using congrArg Prod.snd eq
  · intro all
    obtain ⟨x, eq⟩ := all (none, [])
    cases eq

#print axioms room
#print axioms two
#print axioms outside
#print axioms missing
end Spread
