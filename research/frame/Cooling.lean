import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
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

open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Cooling

-- b = 1/(2σ²). The argument x is a centre, y the position.
def bell (b y x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-b * (x - y)^2) / √(π / b))

theorem line {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (∫⁻ x : ℝ, bell b y x) = 1 := by
  have hi := ((integrable_exp_neg_mul_sq hb).comp_sub_right y).div_const (√(π / b))
  unfold bell
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by
    dsimp; positivity), integral_div, integral_sub_right_eq_self
      (fun z : ℝ => exp (-b * z^2)) y, integral_gaussian, div_self (by positivity),
      ENNReal.ofReal_one]

abbrev Space := ℝ × ℝ × ℝ

def density (b : ℝ) (y x : Space) :=
  bell b y.1 x.1 * (bell b y.2.1 x.2.1 * bell b y.2.2 x.2.2)

theorem three {b : ℝ} (hb : 0 < b) (y : Space) :
    (∫⁻ x : Space, density b y x) = 1 := by
  have m (t : ℝ) : Measurable (bell b t) := by unfold bell; fun_prop
  have pair : Measurable (fun x : ℝ × ℝ => bell b y.2.1 x.1 * bell b y.2.2 x.2) :=
    ((m _).comp measurable_fst).mul ((m _).comp measurable_snd)
  unfold density
  refine Eq.trans (lintegral_prod_mul (μ:=volume) (ν:=volume)
    (m y.1).aemeasurable pair.aemeasurable) ?_
  have pair1 : (∫⁻ x : ℝ × ℝ, bell b y.2.1 x.1 * bell b y.2.2 x.2) = 1 := by
    refine Eq.trans (lintegral_prod_mul (μ:=volume) (ν:=volume)
      (m y.2.1).aemeasurable (m y.2.2).aemeasurable) ?_
    rw [line hb, line hb, one_mul]
  rw [pair1, line hb, one_mul]

-- Integrate all centres, with no distribution over a uniform position
-- and no finite-volume cutoff. For a wave function w is its squared norm.
theorem continuousAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {b : ℝ} (hb : 0 < b) {q : Ω → Space} (hq : Measurable q)
    {w : Ω → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x : Space, ∫⁻ u, density b (q u) x * w u ∂μ) = ∫⁻ u, w u ∂μ := by
  have m : Measurable (Function.uncurry (fun x u => density b (q u) x * w u)) := by
    unfold Function.uncurry density bell
    fun_prop
  rw [lintegral_lintegral_swap m.aemeasurable]
  apply lintegral_congr
  intro u
  have d : Measurable (density b (q u)) := by unfold density bell; fun_prop
  rw [lintegral_mul_const _ d, three hb, one_mul]

theorem averagedFilter {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hs : 0 < σ) {q : Ω → Space} (hq : Measurable q)
    {ψ : Ω → E} (hw : Measurable (fun u => ENNReal.ofReal (‖ψ u‖ ^ 2))) :
    (∫⁻ x : Space, ∫⁻ u, ENNReal.ofReal
      (‖√(density ((2*σ^2)⁻¹) (q u) x).toReal • ψ u‖ ^ 2) ∂μ) =
      ∫⁻ u, ENNReal.ofReal (‖ψ u‖ ^ 2) ∂μ := by
  refine Eq.trans ?_ (continuousAverage (μ:=μ) (b:=(2*σ^2)⁻¹) (by positivity) hq hw)
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro u
  have finite : density ((2*σ^2)⁻¹) (q u) x ≠ ⊤ := by
    unfold density bell
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal finite]

end Cooling
end
#print axioms Cooling.line
#print axioms Cooling.three
#print axioms Cooling.continuousAverage
#print axioms Cooling.averagedFilter
