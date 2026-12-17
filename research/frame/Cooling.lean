import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open Filter Topology
namespace Cooling

/-- A generator term on an operator x. Supply the adjoint as b and absorb
    the square root of the rate into the jump a. -/
noncomputable def jump {R : Type*} [Ring R] [Algebra ℝ R] (a b x : R) : R :=
  a * x * b - (2⁻¹ : ℝ) • (b * a * x + x * (b * a))

theorem identityTest {R I : Type*} [Ring R] [Algebra ℝ R] (h : R)
    (s : Finset I) (a b : I → R) :
    h * 1 - 1 * h + ∑ i ∈ s, jump (a i) (b i) 1 =
      ∑ i ∈ s, (a i * b i - b i * a i) := by
  simp only [mul_one, one_mul, sub_self, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [jump, mul_one, one_mul]
  rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem normal {R I : Type*} [Ring R] [Algebra ℝ R] (h : R)
    (s : Finset I) (a b : I → R) (hn : ∀ i ∈ s, a i * b i = b i * a i) :
    h * 1 - 1 * h + ∑ i ∈ s, jump (a i) (b i) 1 = 0 := by
  rw [identityTest]
  exact Finset.sum_eq_zero fun i hi => sub_eq_zero.mpr (hn i hi)

theorem averaged {R I : Type*} [Ring R] (s : Finset I) (a b : I → R)
    (complete : ∑ i ∈ s, b i * a i = 1)
    (hn : ∀ i ∈ s, a i * b i = b i * a i) :
    ∑ i ∈ s, a i * 1 * b i = 1 := by
  simp only [mul_one]
  exact (Finset.sum_congr rfl hn).trans complete

theorem infinite (a : ℝ) (ha : 0 < a) :
    ¬ ∀ n : ℕ, n * a ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/a)
  exact fun h => ((div_lt_iff₀ ha).mp hn).not_ge (h n)

variable {X : Type*} [MetricSpace X]

theorem limit (u v : X) (f : X → X)
    (h : Tendsto (fun n : ℕ => f^[n] u) atTop (𝓝 v)) (different : v ≠ u) :
    f u ≠ u := by
  intro same
  exact different (tendsto_nhds_unique h (by simp [Function.iterate_fixed same]))

theorem finite (u v : X) (f : X → X)
    (contract : ∀ x y, dist (f x) (f y) ≤ dist x y) (n : ℕ) :
    dist u v ≤ n * dist (f u) u + dist (f^[n] u) v := by
  have bound : dist (f^[n] u) u ≤ n * dist (f u) u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
      exact (dist_triangle _ (f u) _).trans
        (add_le_add ((contract _ u).trans ih) le_rfl)
  rw [dist_comm] at bound
  exact (dist_triangle u _ v).trans (add_le_add bound le_rfl)

/-- Two transition rates. The excited population loses b p per unit time. -/
theorem imbalance (a b : ℝ) (ha : 0 ≤ a) (hb : a < b) :
    a * (1 - 1/2) - b * (1/2) < 0 ∧
    ∀ p : ℝ, (a * (1 - p) - b * p = 0 ↔ p = a / (a+b)) := by
  refine ⟨by linarith, fun p => ?_⟩
  rw [eq_div_iff (by linarith : a+b ≠ 0)]
  constructor <;> intro h <;> linarith

end Cooling
#print axioms Cooling.identityTest
#print axioms Cooling.normal
#print axioms Cooling.infinite
#print axioms Cooling.limit
#print axioms Cooling.finite
#print axioms Cooling.averaged
#print axioms Cooling.imbalance
