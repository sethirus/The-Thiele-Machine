import DeskForever
import Mathlib.Algebra.BigOperators.Fin

/- Seven open places and one shut. Each row names the two buttons
whose common destination on that row is the button's own number. -/
open Finset DeskForever
namespace EqualDenominator

def destinations (second : Bool) (x : Fin 8) : ℕ × ℕ :=
  if second then
    [(2,5),(2,5),(3,5),(4,6),(3,6),(4,6),(0,1)].getD x.val (8,8)
  else
    [(5,6),(2,6),(3,5),(4,5),(2,3),(4,6),(0,1)].getD x.val (8,8)

def press (b : Bool) (i : Fin 7) (x : Fin 8) : Fin 8 :=
  if x.val = i.val then 7
  else if (destinations b x).1 = i.val ∨ (destinations b x).2 = i.val
       then i.castSucc else x

def weights (b : Bool) (x : Fin 8) :=
  (if b then [6,6,6,7,8,9,12,12] else [5,5,7,8,9,10,10,10]).getD x.val 0

theorem feasible : ∀ b, (∀ x, 1 ≤ weights b x ∧ weights b x ≤ weights b 7) ∧
    (∀ i y, (∑ x ∈ univ.filter (fun x => press b i x = y), weights b x) ≤ weights b y * 2) := by
  decide +kernel

theorem common : (∀ b, (∑ i : Fin 7, weights b i.castSucc) = 54 ∧
    weights b 7 = 2 * weights b 0 ∧
    ∀ i : Fin 7, weights b 0 ≤ weights b i.castSucc ∧
      (∑ x : Fin 7, if press b i x.castSucc = i.castSucc then weights b x.castSucc else 0)
        = 2 * weights b i.castSucc) ∧
    (∀ b i, (univ.filter (fun x => press b i x = i.castSucc)).card =
      [1,1,2,2,2,3,3].getD i.val 0 ∧
      (univ.filter (fun x => press b i x = 7)).card = 2 ∧
      ∀ y, y ≠ i.castSucc → y ≠ 7 → (univ.filter (fun x => press b i x = y)).card ≤ 1) := by
  decide +kernel

theorem minimum (b : Bool) (u : Fin 8 → ℕ)
    (h : Reserve univ (press b) (fun _ => 2) u) : weights b 7 ≤ u 6 := by
  have pos := h.1 0 (mem_univ _)
  have a := h.2 0 0
  have c := h.2 1 1
  have d := h.2 2 2
  have e := h.2 3 3
  have f := h.2 4 4
  have g := h.2 5 5
  have j := h.2 6 6
  cases b <;>
    simp [sum_filter, Fin.sum_univ_succ, press, destinations, weights] at a c d e f g j ⊢
  · have u6 : u 6 = 2*u 0 := by linarith
    have diff : u 6 + 10*u 2 = 10*u 3 := by linarith
    omega
  · have u6 : u 6 = 2*u 0 := by linarith
    have diff : u 6 + 12*u 0 = 12*u 3 := by linarith
    omega

theorem exact (b : Bool) (W : ℕ) :
    (∃ u, Reserve univ (press b) (fun _ => 2) u ∧ ∀ x, u x ≤ W) ↔
      (if b then 12 else 10) ≤ W := by
  have m : weights b 7 = (if b then 12 else 10) := by cases b <;> rfl
  rw [←m]
  constructor
  · rintro ⟨u,h,cap⟩
    exact (minimum b u h).trans (cap 6)
  · intro cap
    exact ⟨weights b, ⟨fun x _ => ((feasible b).1 x).1, (feasible b).2⟩,
      fun x => ((feasible b).1 x).2.trans cap⟩

-- The primitive integer vectors sum to 54. A candidate denominator
-- below 54 fails on at least one of the seven probabilities.
theorem denominator : ∀ b, ∀ m : Fin 54, 0 < m.val →
    ∃ i : Fin 7, ¬ 54 ∣ m.val * weights b i.castSucc := by
  decide +kernel

theorem fractional (b : Bool) (W : ℝ) :
    (∃ v, RealReserve univ (press b) (fun _ => 2) v ∧ ∀ x, v x ≤ W) ↔ 2 ≤ W := by
  constructor
  · rintro ⟨v,h,cap⟩
    have lo := h.2.1 0 (mem_univ _)
    have hi := cap 6
    have a := h.2.2 0 0
    have c := h.2.2 1 1
    have d := h.2.2 2 2
    have e := h.2.2 3 3
    have f := h.2.2 4 4
    have g := h.2.2 5 5
    have j := h.2.2 6 6
    cases b <;> simp [sum_filter, Fin.sum_univ_succ, press, destinations] at a c d e f g j <;> linarith
  · intro bound
    let u := fun x => (weights b x : ℝ)
    have base : ∀ b x, weights b 0 ≤ weights b x := by decide +kernel
    have low (x) : u 0 ≤ u x := by dsimp [u]; exact_mod_cast base b x
    have high (x) : u x ≤ 2 * u 0 := by
      have h := ((feasible b).1 x).2.trans_eq (common.1 b).2.1
      dsimp [u]
      exact_mod_cast h
    have pos : 0 < u 0 := by
      have h : 1 ≤ u 0 := by dsimp [u]; exact_mod_cast ((feasible b).1 0).1
      linarith
    have R : Reserve univ (press b) (fun _ => 2) (weights b) :=
      ⟨fun x _ => ((feasible b).1 x).1, (feasible b).2⟩
    refine ⟨fun x => u x / u 0, ⟨fun x => div_nonneg (pos.le.trans (low x)) pos.le,
      fun x _ => (one_le_div pos).mpr (low x), ?_⟩, fun x => ?_⟩
    · intro i y
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_right_comm (u y)]
      exact mul_le_mul_of_nonneg_right ((asReal _ _ _ R).2.2 i y) (inv_nonneg.mpr pos.le)
    · exact ((div_le_iff₀ pos).mpr (high x)).trans bound
end EqualDenominator
#print axioms EqualDenominator.common
#print axioms EqualDenominator.exact
#print axioms EqualDenominator.denominator
#print axioms EqualDenominator.fractional
